import Cattrace.Bicategory.Monoidal.TensoratorUnitCells
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.ShadowRearrangement
import Cattrace.Bicategory.Monoidal.DualPairHomEquiv

/-!
# Removal of an identity box along a slot program: the conjugation steps

DAG node `lem_slot_removal_steps`. The closed-slot identities `gamma2Slot_eq`, `gamma2SlotR_eq`
(`lem_3_fold_twisting_gamma2_eq_slot`, `lem_3_fold_twisting_gamma2_eq_slot_right`) state that the slot family
`gamma2Slot Z`, `gamma2SlotR Z` of `def_3_fold_twisting_gamma2` at `Z = U_A` is `γ₂` conjugated by the removal of
the identity box `U_A ⊗ U_R` (`unitBoxC4`, `unitBoxC5` and their right twins). The generated programs of the slot
families are `γ₂`'s programs with the box carried along: every step that does not move the box is `γ₂`'s step
whiskered, with the identity box a passive factor of the word, and the steps that move the box or carry it across
a crossing are unit axioms of the tensorator, of the braiding and of the associator. The identities are proved
step by step along the generated composites, and this module holds what every step needs:

* `conjStepRight`, `conjStepLeft`: a brick on two adjacent factors of a word commutes with a 2-cell on the rest
  of the word (`whisker_exchange` through the associators, resp. the unitor, of `B`): with the 2-cell the removal
  of the identity box, each step of the program that does not move the box is one instance, under the
  `whiskerLeft`s that place the brick in the word.
* `tensorIdIso`, `tensorIdNest`, `removeFactor`, `removeIdBox`: the removal of the identity box at the front of a
  word, its (nested) unit constraint `μ : e ≅ U` followed by the left unitor of `B`, stated on `𝟙 X ⊗ₘ 𝟙 Y` (the form
  the generated words carry) so that the instances match syntactically; `removeIdBox_eq_mapId` identifies it with
  the landed `unitBoxC4R`-style cell `whiskerRightIso ((tensorFun B).mapId (X, Y)) t ≪≫ λ_ t`.
* `boxMoveSquare`, `boxMoveSquareFwd`: the square of a box move backwards / forwards past a brick, given the brick's
  unit form; `unitSwapIso` and its calculus (`unitSwap_removal`, `unitSwap_removal_inv`, `unitSwapIso_comp`, `_conj`,
  `_refl_refl`, `Pseudofunctor.mapComp_conj_unitSwapIso`, `unitSwapIso_prod`; G3, worker a0426): the unit swap of an
  identity-like factor past a 1-cell, the common form of every box-moving brick at `Z = U_A`; the bridges
  `boxMoveSquare_unitSwap`, `boxMoveSquareFwd_unitSwap` identify the two formulations.
* the bricks at the identity: `blockInterchange_id_left_inv`, `blockInterchange_id_unit_hom`,
  `blockInterchange_id_right_hom`, `blockInterchange_id_right`, `runitNat_id` (the unit axiom of `R`,
  `StrongTrans.naturality_id`), `tlComp₂₂_unitSwapIso` (`U_W ⊗ −` carries unit swaps to unit swaps, the removals coming
  out in the generated `tlWhisk … ≪≫ mapId` shape); `runitInvNaturality_id_unit` (the unit axiom of `R•`, `StrongTrans.naturality_id` of `(runitEquiv B).inv`);
  `unitSwapIso_of_natural`, `lunitNat_id`, `assocInvNat_id_id_id`, `assocInvNat_natural_third`, `assocInvNat_id_id_box`,
  `blockInterchange_id_right_box`, `lunitNat_id_box` and the removal-vocabulary variants `blockInterchange_id_right_nest`,
  `blockInterchange_id_left_inv'`, `runitNat_id'`, `lunitNat_id'` (G3, worker a0426: the bricks of the left slot family);
  `glue₃_coherence`, `unitSwapIso_glue₃`, `conjStepRight₁₂` (the `1 ↦ 2` conjugation step), `assocInvNat_id_id_box'`,
  `lunitNat_id_box'`, `sinkBottomPast_id_box` (a0426, v6).
* `braidNat_box`, `assocNat_natural`, `assocInvNat_natural`, `assocNat_id_id_id`, `assocNat_box`, `assocInvNat_box`
  (the cells of `a`, `a•`, `b` at identity boxes are unit swaps through the nested unit constraints; `nestLeft_eq`,
  `nestRight_eq` the two orders of nesting); `Obj.homIdIso` (the nested unit constraint of a stacking's identity box) and
  **`Word.transport_id`**: `Word.transport (U_X) w = unitSwapIso (homIdIso s) (homIdIso t) w(X)`, by induction on the
  word — the box moves of a slot program across a crossing read it. `Obj.homIdIso_atom_some/_atom_none/_tensor_some/_tensor_none`, `Word.transport_id_symm_conj` (the transport
  backwards with the splittings of the box, as the generated bricks read it), the conversions `tlWhisk_trans`,
  `tlWhisk_symm`, `tlWhisk_refl`, `tensorIdNest_refl'`, `tensorIdNest_symm_eq`, `tlWhisk_trans_tensorIdNest`,
  `tlWhisk_symm_trans_tensorIdNest`, `map₂Iso_prod_refl_symm_trans_tensorIdNest`, `tensorIdNest_eq`,
  `unitSwapIso_symm_conj` (a0426, v7).
* `squarePaste` and its calculus (`squarePaste_hom`, `squarePaste_hcomp`, `squarePaste_unit`, `squarePaste_prod`,
  `prod_conj`): the vertical pasting of two squares along a common edge, the shape of a pseudonaturality cell at a
  composite 1-cell; `Pseudofunctor.map₂_associator_inv`, `Pseudofunctor.mapComp_conj_squarePaste`,
  `Pseudofunctor.mapComp_conj_conj` (a pseudofunctor carries pastings and conjugations through its tensorators).
* `Obj.homComp f g s : s.hom (f ≫ g) ≅ s.hom f ≫ s.hom g` (the comparison of the 1-cell on the hole at a composite)
  and **`Word.transport_comp`**: `Word.transport (f ≫ g) w = whiskerRightIso (homComp s) w(X'') ≪≫
  squarePaste (transport f w) (transport g w) ≪≫ whiskerLeftIso w(X) (homComp t).symm`, by induction on the word
  (`braidNat_comp`, `assocNat_comp`, `assocInvNat_comp` from `StrongTrans.naturality_comp` of `b`, `a`, `a•`; the
  strand-vocabulary cases `transport_comp_braid`, `_assoc`, `_assocInv`, `_whiskerL`, `_whiskerR`;
  `map₂Iso_prod_trans_left/right`) — the slot bricks at an opened slot read it: the transport of the composite
  1-cell on the bundle is the pasting of the transports of its factors (a3502's statement, `.id` case and
  `braidNat_comp`; completed by a0426, v8).
* `braidNat_paste_unit₁`, `braidNat_paste_unit₂`, `braidNat_interchange_paste`: two events `f`, `g` on the two
  strands of a braiding cross it in either order, the two pastings of `b_{(f,U)}`, `b_{(U,g)}` agreeing up to the
  `blockInterchange` of the two blocks before and after the crossing (a0426, v8; the braid-letter case of the
  transport-commutation family of the γ₁ bridge).
* **Two events cross a block crossing in either order** (a0426, v9). Generic: `StrongTrans.squarePaste_naturality`,
  `StrongTrans.naturality_conj`, `StrongTrans.squarePaste_interchange`, `StrongTrans.squarePaste_comm` (the pasted
  naturality squares of a pseudonatural transformation at `p` then `q` and at `q'` then `p'` agree up to an interchange
  `θ : p ≫ q ≅ q' ≫ p'` carried through the two pseudofunctors, `postNat`); `postNat_comp`, `postNat_prod`,
  `postNat_prodAssocInv`, `postNat_assocSource`, `postNat_assocTarget` (squares carried through composites, products,
  the strict rebracketing and the two endpoints of the associator), `postNat_squarePaste_comm` (a letter commutation
  carried through a pseudofunctor), `squarePaste_hcomp_refl`, `squarePaste_hcomp_conj` (letter commutations paste
  along a composite word, the middle interchange cancelling), `idNat_squarePaste_comm` (the unit letter);
  `nestedInterchangeR`, `nestedInterchangeL` (two events spread over three strands interchanged strand by strand, on
  `Z ⊗ (W ⊗ T)` and `(Z ⊗ W) ⊗ T`); monoidal: `tlComp₂₂_eq_postNat`, `blockInterchange_eq_postNat` (`U_W ⊗ −` on a
  rewriting and the block interchange as squares carried through `⊗`; v10: moved to `Cattrace.MonoidalBicategory` under
  `[MonoidalBicategory B]`, names kept). Braided: `blockCross`, the words `crossWordW`, `crossWordT`, `crossWordZ` (the block
  crossing `⟦Z ▷ W⟧ = a• ⊙ (b ⊗ U) ⊙ a` with the hole on `W`, `T`, `Z`), `crossNat z w t` (its pseudonaturality square at
  1-cells on the three strands; `transport_crossWordW/T/Z`: the transports are its unit instances),
  `blockInterchangeIdle`, the letter commutations `crossLetter_assocInv`,
  `crossLetter_braid`, `crossLetter_assoc`, **`crossNat_squarePaste_comm`** (the general form, any two events on the
  three strands) and its instances **`transport_cross_comm_TW`** (events on `T` and `W`: interchanges
  `tlComp₂₂ Z (blockInterchange g f)` before, `blockInterchangeIdle g (tlComp₂₂ Z (ρ_ f ≪≫ (λ_ f).symm))` after) and
  **`transport_cross_comm_ZW`** (events on `Z` and `W`) — the box moves of the γ₁ bridge across a crossing (steps 19,
  24, 25, 27, 29, 31, 33, 35 of the left side) read them.

Template of a matched step (`EqSteps` part modules): with `rₖ : Wₖ^{U_A} ≅ Wₖ'` the removal iso of the `k`-th word
(`whiskerLeftIso`s down to the box, then `removeIdBox`), `(slotStepₖ (𝟙 A)).hom ≫ rₖ₊₁.hom = rₖ.hom ≫ (γStepₖ).hom`
is proved by `simp only [the four definitions, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
removeFactor, Category.assoc, ← Bicategory.whiskerLeft_comp]` followed by the rewrites of `conjStepRight` inlined,
`rw [← associator_naturality_right, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]` (brick
before the box; for a brick rewriting `m` factors into `n`, `(n−1)` times the first and `(m−1)` times the last
rewrite), or those of `conjStepLeft`, `rw [whisker_exchange_assoc, leftUnitor_naturality]` (brick after the box,
shape-independent); the packaged lemmas state what the rewrites do, the inlined forms match the generated terms.
A box-moving step is `(slotStepₖ (𝟙 A)).hom ≫ rₖ.hom = rₖ₋₁.hom`, proved by the same `simp only` and then
`rw [blockInterchange_id_left_hom, unitSwap_removal_inv]` (bare brick, box carried backwards),
`rw [blockInterchange_id_left_symm, tlComp₂₂_unitSwapIso', unitSwap_removal]` (brick under `tlComp₂₂`, forwards) or
`rw [blockInterchange_id_left_eq, tlComp₂₂_symm, tlComp₂₂_unitSwapIso', Iso.symm_hom, unitSwap_removal_inv]`
(under `tlComp₂₂`, backwards).
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- A brick `θ` on two adjacent factors `a ⊙ b` of a word commutes with a 2-cell `ρ` on the rest `r` of the word
(the removal of the identity box there): `whisker_exchange` through the associators of `B`. The matched steps of a
slot program at the identity are instances: the slot step `a•_{a,b,r} ⊙ (θ ▷ r) ⊙ a_{a',b',r}` followed by the removal
`a' ◁ b' ◁ ρ` equals the removal `a ◁ b ◁ ρ` followed by the plain step. -/
theorem conjStepRight {X Y Z W : B} {a a' : X ⟶ Y} {b b' : Y ⟶ Z} (θ : a ≫ b ⟶ a' ≫ b') {r r' : Z ⟶ W}
    (ρ : r ⟶ r') :
    (α_ a b r).inv ≫ θ ▷ r ≫ (α_ a' b' r).hom ≫ a' ◁ b' ◁ ρ =
      a ◁ b ◁ ρ ≫ (α_ a b r').inv ≫ θ ▷ r' ≫ (α_ a' b' r').hom := by
  rw [← associator_naturality_right, ← Category.assoc (θ ▷ r), ← whisker_exchange, Category.assoc,
    ← Category.assoc ((α_ a b r).inv), ← associator_inv_naturality_right]
  simp only [Category.assoc]

/-- The removal of an identity factor `e ≅ U` (`μ : e ⟶ U_X`, e.g. the unit constraint of `⊗` at an identity
box) at the front of a word commutes with a 2-cell `ψ` on the rest of the word: `whisker_exchange` and the
naturality of the left unitor of `B`. The matched steps of a slot program whose brick lies after the identity box
are instances. -/
theorem conjStepLeft {X Y : B} {e : X ⟶ X} (μ : e ⟶ 𝟙 X) {t t' : X ⟶ Y} (ψ : t ⟶ t') :
    (μ ▷ t ≫ (λ_ t).hom) ≫ ψ = e ◁ ψ ≫ μ ▷ t' ≫ (λ_ t').hom := by
  rw [← Category.assoc (e ◁ ψ), whisker_exchange]
  simp only [Category.assoc, leftUnitor_naturality]

/-- The removal of an identity factor `e` (with its unit constraint `μ : e ≅ U_X`) at the front of the word `t`: `μ`
whiskered, then the left unitor of `B`. The removal iso of a slot word at `Z = U_A` is this cell under the
`whiskerLeft`s down to the box, with `μ` the (nested) unit constraint of the box's factor. -/
def removeFactor {X : B} {e : X ⟶ X} (μ : e ≅ 𝟙 X) {W : B} (t : X ⟶ W) : e ≫ t ≅ t :=
  whiskerRightIso μ t ≪≫ λ_ t

/-- The removal as a 2-cell, `μ.hom ▷ t ≫ (λ_ t).hom`: the shape the template's `whisker_exchange` step reads. -/
theorem removeFactor_hom {X : B} {e : X ⟶ X} (μ : e ≅ 𝟙 X) {W : B} (t : X ⟶ W) :
    (removeFactor μ t).hom = μ.hom ▷ t ≫ (λ_ t).hom :=
  rfl

/-- The square of a box move: a brick `θ : G ⊙ e' ⟶ e ⊙ G` carrying an identity factor `e'` (unit constraint `μ'`)
backwards past `G`, where it becomes `e` (unit constraint `μ`), equals the unit cells when `θ` is the interchange at
identities, `θ = (G ◁ μ') ⊙ r°_G ⊙ (l°_G)⁻¹ ⊙ (μ⁻¹ ▷ G)` (`blockInterchange_id_unit` for `blockInterchange (𝟙 A) G`):
the slot step `a• ⊙ (θ ▷ t) ⊙ a` followed by the removal of `e` is the removal of `e'` under `G ◁`. Every box move
past a brick on another strand is an instance under the prefix. -/
theorem boxMoveSquare {X Y W : B} (G : X ⟶ Y) {e : X ⟶ X} {e' : Y ⟶ Y} (μ : e ≅ 𝟙 X) (μ' : e' ≅ 𝟙 Y)
    (θ : G ≫ e' ⟶ e ≫ G) (hθ : θ = G ◁ μ'.hom ≫ (ρ_ G).hom ≫ (λ_ G).inv ≫ μ.inv ▷ G) (t : Y ⟶ W) :
    (α_ G e' t).inv ≫ θ ▷ t ≫ (α_ e G t).hom ≫ μ.hom ▷ (G ≫ t) ≫ (λ_ (G ≫ t)).hom =
      G ◁ (μ'.hom ▷ t ≫ (λ_ t).hom) := by
  subst hθ
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc]
  rw [← comp_whiskerRight_assoc μ.inv μ.hom, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    ← associator_inv_naturality_middle_assoc, Bicategory.whiskerLeft_comp]
  congr 1
  bicategory

/-- The square of a box move forwards: a brick `θ : e ⊙ G ⟶ G ⊙ e'` carrying the identity factor `e` (unit constraint
`μ`) forwards past `G`, where it becomes `e'` (unit constraint `μ'`), equals the unit cells when `θ` is the inverse
interchange at identities, `θ = (μ ▷ G) ⊙ l°_G ⊙ (r°_G)⁻¹ ⊙ (G ◁ μ'⁻¹)` (`(blockInterchange (𝟙 A) G).symm`): the slot
step `a• ⊙ (θ ▷ t) ⊙ a` followed by the removal of `e'` under `G ◁` is the removal of `e`. -/
theorem boxMoveSquareFwd {X Y W : B} (G : X ⟶ Y) {e : X ⟶ X} {e' : Y ⟶ Y} (μ : e ≅ 𝟙 X) (μ' : e' ≅ 𝟙 Y)
    (θ : e ≫ G ⟶ G ≫ e') (hθ : θ = μ.hom ▷ G ≫ (λ_ G).hom ≫ (ρ_ G).inv ≫ G ◁ μ'.inv) (t : Y ⟶ W) :
    (α_ e G t).inv ≫ θ ▷ t ≫ (α_ G e' t).hom ≫ G ◁ (μ'.hom ▷ t ≫ (λ_ t).hom) =
      μ.hom ▷ (G ≫ t) ≫ (λ_ (G ≫ t)).hom := by
  subst hθ
  simp only [comp_whiskerRight, Category.assoc, Bicategory.whiskerLeft_comp,
    ← associator_inv_naturality_left_assoc, associator_naturality_middle_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp]
  congr 1
  bicategory

end Generic

section UnitSwap

variable {B : Type u} [Bicategory.{w, v} B]

/-- The swap of an identity-like factor past a 1-cell through the unitors of `B`: for `ι : e ≅ U_X`, `ι' : e' ≅ U_{X'}`
and `g : X ⟶ X'`, `e ⊙ g ≅ g ⊙ e'` is `(ι ▷ g) ; l_g ; r_g⁻¹ ; (g ◁ ι'⁻¹)`. Every step of a slot program that moves the
identity box `Z = U_A` past a factor, or carries it across a crossing, is one of these (the unit axioms of the
bricks, `blockInterchange_id_unit` and its kin), and `unitSwap_removal` is what the step-by-step comparison needs. -/
def unitSwapIso {X X' : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X') (g : X ⟶ X') :
    e ≫ g ≅ g ≫ e' :=
  whiskerRightIso ι g ≪≫ λ_ g ≪≫ (ρ_ g).symm ≪≫ whiskerLeftIso g ι'.symm

theorem unitSwapIso_hom {X X' : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X') (g : X ⟶ X') :
    (unitSwapIso ι ι' g).hom = ι.hom ▷ g ≫ (λ_ g).hom ≫ (ρ_ g).inv ≫ g ◁ ι'.inv := by
  simp [unitSwapIso]

theorem unitSwapIso_inv {X X' : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X') (g : X ⟶ X') :
    (unitSwapIso ι ι' g).inv = g ◁ ι'.hom ≫ (ρ_ g).hom ≫ (λ_ g).inv ≫ ι.inv ▷ g := by
  simp [unitSwapIso]

/-- A box-moving step (the unit swap `σ` of the box `e` past `g`, on the first two factors of the word `e ⊙ g ⊙ r`)
followed by the removal of the box at its new place is the removal at its old place:
`a•_{e,g,r} ; (σ ▷ r) ; a_{g,e',r} ; (g ◁ ((ι' ▷ r) ; l_r)) = (ι ▷ (g ⊙ r)) ; l_{g ⊙ r}`. -/
theorem unitSwap_removal {X X' W : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X') (g : X ⟶ X')
    (r : X' ⟶ W) :
    (α_ e g r).inv ≫ (unitSwapIso ι ι' g).hom ▷ r ≫ (α_ g e' r).hom ≫ g ◁ (ι'.hom ▷ r ≫ (λ_ r).hom) =
      ι.hom ▷ (g ≫ r) ≫ (λ_ (g ≫ r)).hom := by
  rw [unitSwapIso_hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, whiskerLeft_id, Category.id_comp]
  bicategory

/-- The same step read backwards (the box `e'` after `g` moved to before `g` by `σ⁻¹`), followed by the removal at
its new place: `a•_{g,e',r} ; (σ⁻¹ ▷ r) ; a_{e,g,r} ; (ι ▷ (g ⊙ r)) ; l_{g ⊙ r} = g ◁ ((ι' ▷ r) ; l_r)`. -/
theorem unitSwap_removal_inv {X X' W : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X') (g : X ⟶ X')
    (r : X' ⟶ W) :
    (α_ g e' r).inv ≫ (unitSwapIso ι ι' g).inv ▷ r ≫ (α_ e g r).hom ≫ ι.hom ▷ (g ≫ r) ≫ (λ_ (g ≫ r)).hom =
      g ◁ (ι'.hom ▷ r ≫ (λ_ r).hom) := by
  rw [← unitSwap_removal ι ι' g r]
  simp only [← Category.assoc]
  simp

/-- Unit swaps compose along a composite 1-cell: the swap of `e` past `g ⊙ h` is the swap past `g`, then past `h`
(with the associators of `B` placing them), as every box carried across several factors is. -/
theorem unitSwapIso_comp {X X' X'' : B} {e : X ⟶ X} {e' : X' ⟶ X'} {e'' : X'' ⟶ X''} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X')
    (ι'' : e'' ≅ 𝟙 X'') (g : X ⟶ X') (h : X' ⟶ X'') :
    (α_ e g h).symm ≪≫ whiskerRightIso (unitSwapIso ι ι' g) h ≪≫ α_ g e' h ≪≫
        whiskerLeftIso g (unitSwapIso ι' ι'' h) ≪≫ (α_ g h e'').symm =
      unitSwapIso ι ι'' (g ≫ h) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, unitSwapIso_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, whiskerLeft_id, Category.id_comp]
  bicategory

/-- A unit swap conjugated by isomorphisms of the two boxes is the unit swap for the composed removals. -/
theorem unitSwapIso_conj {X X' : B} {e₀ e : X ⟶ X} {e₀' e' : X' ⟶ X'} (φ : e₀ ≅ e) (ι : e ≅ 𝟙 X) (φ' : e₀' ≅ e')
    (ι' : e' ≅ 𝟙 X') (g : X ⟶ X') :
    whiskerRightIso φ g ≪≫ unitSwapIso ι ι' g ≪≫ whiskerLeftIso g φ'.symm = unitSwapIso (φ ≪≫ ι) (φ' ≪≫ ι') g := by
  ext
  simp [unitSwapIso_hom]

/-- The unit swap of the trivial boxes `U_X`, `U_{X'}` (removals `Iso.refl`) is `r_g ; l_g⁻¹`. -/
theorem unitSwapIso_refl_refl {X X' : B} (g : X ⟶ X') :
    unitSwapIso (Iso.refl (𝟙 X)) (Iso.refl (𝟙 X')) g = λ_ g ≪≫ (ρ_ g).symm := by
  ext
  simp [unitSwapIso_hom]

/-- A pseudofunctor carries a unit swap to a unit swap: `F` applied to the swap of `e` past `g`, conjugated by the
tensorators `χ_{e,g}`, `χ_{g,e'}`, is the swap of `F(e)` past `F(g)` through `F(ι) ; ι^F_X`, `F(ι') ; ι^F_{X'}`
(the unit axioms `map₂_left_unitor`, `map₂_right_unitor` of `F` and its naturality on whiskerings). -/
theorem Pseudofunctor.mapComp_conj_unitSwapIso {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂}
    [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D) {X X' : C} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X')
    (g : X ⟶ X') :
    (F.mapComp e g).symm ≪≫ F.map₂Iso (unitSwapIso ι ι' g) ≪≫ F.mapComp g e' =
      unitSwapIso (F.map₂Iso ι ≪≫ F.mapId X) (F.map₂Iso ι' ≪≫ F.mapId X') (F.map g) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    unitSwapIso_hom, PrelaxFunctor.map₂_comp, F.map₂_whisker_right, F.map₂_whisker_left, F.map₂_left_unitor,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [F.mapComp_id_right_hom]
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, Iso.inv_hom_id, PrelaxFunctor.map₂_id, Category.id_comp]

/-- In the product bicategory the unit swaps are componentwise. -/
theorem unitSwapIso_prod {X X' Y Y' : B} {e : X ⟶ X} {e' : X' ⟶ X'} {f : Y ⟶ Y} {f' : Y' ⟶ Y'} (ι : e ≅ 𝟙 X)
    (ι' : e' ≅ 𝟙 X') (κ : f ≅ 𝟙 Y) (κ' : f' ≅ 𝟙 Y') (g : X ⟶ X') (h : Y ⟶ Y') :
    Iso.prod (unitSwapIso ι ι' g) (unitSwapIso κ κ' h) =
      unitSwapIso (Iso.prod ι κ) (Iso.prod ι' κ') (g ×ₘ h) :=
  Iso.ext (Prod.ext rfl rfl)

/-- The unit swap of a box past the identity 1-cell is the pair of unitors `r_e ; l_e⁻¹` (the `id` case of a word's
transport at the identity). -/
theorem unitSwapIso_id {X : B} {e : X ⟶ X} (ι : e ≅ 𝟙 X) : unitSwapIso ι ι (𝟙 X) = ρ_ e ≪≫ (λ_ e).symm := by
  ext
  rw [unitSwapIso_hom, Iso.trans_hom, Iso.symm_hom, ← cancel_mono (λ_ e).hom]
  simp only [Category.assoc, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- `unitSwapIso_conj` read backwards: a unit swap conjugated by isomorphisms of the boxes, inverted, is the
inverse unit swap for the composed removals (the shape of a box carried backwards across a crossing by
`Word.transport`, with the splitting of the box into its strands before and after). -/
theorem unitSwapIso_conj_symm {X X' : B} {e₀ e : X ⟶ X} {e₀' e' : X' ⟶ X'} (φ : e₀ ≅ e) (ι : e ≅ 𝟙 X)
    (φ' : e₀' ≅ e') (ι' : e' ≅ 𝟙 X') (g : X ⟶ X') :
    whiskerLeftIso g φ' ≪≫ (unitSwapIso ι ι' g).symm ≪≫ whiskerRightIso φ.symm g =
      (unitSwapIso (φ ≪≫ ι) (φ' ≪≫ ι') g).symm := by
  rw [← unitSwapIso_conj]
  ext
  simp

/-- `unitSwap_removal_inv` with the removals of the two words given in any form equal to the swap's
(`ν.hom = μ.hom`, `ν'.hom = μ'.hom`): the generated removal isos carry the nested unit constraints, the unit swap
of a transported box the composed splittings; the two agree as 2-cells. -/
theorem unitSwap_removal_inv_of_eq {X X' W : B} {e : X ⟶ X} {e' : X' ⟶ X'} (μ ν : e ≅ 𝟙 X) (μ' ν' : e' ≅ 𝟙 X')
    (g : X ⟶ X') (r : X' ⟶ W) (hν : ν.hom = μ.hom) (hν' : ν'.hom = μ'.hom) :
    (α_ g e' r).inv ≫ (unitSwapIso μ μ' g).inv ▷ r ≫ (α_ e g r).hom ≫ ν.hom ▷ (g ≫ r) ≫ (λ_ (g ≫ r)).hom =
      g ◁ (ν'.hom ▷ r ≫ (λ_ r).hom) := by
  rw [hν, hν']
  exact unitSwap_removal_inv μ μ' g r

end UnitSwap

section Bridges

variable {B : Type u} [Bicategory.{w, v} B]

/-- `boxMoveSquare` at the inverse unit swap is `unitSwap_removal_inv`: the two formulations of the backward box move
agree. -/
theorem boxMoveSquare_unitSwap {X Y W : B} (G : X ⟶ Y) {e : X ⟶ X} {e' : Y ⟶ Y} (μ : e ≅ 𝟙 X) (μ' : e' ≅ 𝟙 Y)
    (t : Y ⟶ W) :
    (α_ G e' t).inv ≫ (unitSwapIso μ μ' G).inv ▷ t ≫ (α_ e G t).hom ≫ μ.hom ▷ (G ≫ t) ≫ (λ_ (G ≫ t)).hom =
      G ◁ (μ'.hom ▷ t ≫ (λ_ t).hom) :=
  boxMoveSquare G μ μ' _ (unitSwapIso_inv μ μ' G) t

/-- `boxMoveSquareFwd` at the unit swap is `unitSwap_removal`: the two formulations of the forward box move agree. -/
theorem boxMoveSquareFwd_unitSwap {X Y W : B} (G : X ⟶ Y) {e : X ⟶ X} {e' : Y ⟶ Y} (μ : e ≅ 𝟙 X) (μ' : e' ≅ 𝟙 Y)
    (t : Y ⟶ W) :
    (α_ e G t).inv ≫ (unitSwapIso μ μ' G).hom ▷ t ≫ (α_ G e' t).hom ≫ G ◁ (μ'.hom ▷ t ≫ (λ_ t).hom) =
      μ.hom ▷ (G ≫ t) ≫ (λ_ (G ≫ t)).hom :=
  boxMoveSquareFwd G μ μ' _ (unitSwapIso_hom μ μ' G) t

end Bridges

section UnitSwap2

variable {B : Type u} [Bicategory.{w, v} B]

/-- A family of cells natural in the box is a unit swap as soon as it is one at the identity: if
`σ : e₀ ⊙ g ≅ g ⊙ e₀'` satisfies `(φ ▷ g) ; unitSwapIso ι ι' g = σ ; (g ◁ φ')` for `φ : e₀ ≅ e`, `φ' : e₀' ≅ e'`
(the naturality of the family at `φ`, `φ'`, with its value at `e`, `e'` the unit swap), then `σ` is the unit swap
for the removals `φ ; ι`, `φ' ; ι'`. -/
theorem unitSwapIso_of_natural {X X' : B} {e₀ e : X ⟶ X} {e₀' e' : X' ⟶ X'} (φ : e₀ ≅ e) (ι : e ≅ 𝟙 X)
    (φ' : e₀' ≅ e') (ι' : e' ≅ 𝟙 X') (g : X ⟶ X') (σ : e₀ ≫ g ≅ g ≫ e₀')
    (h : φ.hom ▷ g ≫ (unitSwapIso ι ι' g).hom = σ.hom ≫ g ◁ φ'.hom) :
    σ = unitSwapIso (φ ≪≫ ι) (φ' ≪≫ ι') g := by
  rw [← unitSwapIso_conj]
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, ← Category.assoc, h]
  simp

end UnitSwap2

section Removal

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The unit constraint of `⊗` at an identity box, `U_X ⊗ U_Y ≅ U_{X⊗Y}`, stated on `𝟙 X ⊗ₘ 𝟙 Y` (the factor the
generated slot words carry at `Z = U_A`), so that instances match the words syntactically. -/
def tensorIdIso (X Y : B) : 𝟙 X ⊗ₘ 𝟙 Y ≅ 𝟙 (X ⊗ Y) :=
  (tensorFun B).mapId (X, Y)

/-- The unit constraint of `⊗` nested one tensor factor deeper: from `μ : e ≅ U_Y` the iso `U_X ⊗ e ≅ U_{X⊗Y}`
(`⊗` applied to `(1, μ)`, then `tensorIdIso`). After a box move the identity box of a slot word sits as
`U_X ⊗ (U_Y ⊗ (U_A ⊗ U_R))`; its unit constraint is `tensorIdNest X (tensorIdNest Y (tensorIdIso A R))`. -/
def tensorIdNest (X : B) {Y : B} {e : Y ⟶ Y} (μ : e ≅ 𝟙 Y) : 𝟙 X ⊗ₘ e ≅ 𝟙 (X ⊗ Y) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 X)) μ) ≪≫ tensorIdIso X Y

/-- The removal of the plain identity box `U_X ⊗ U_Y`: `removeFactor (tensorIdIso X Y) t`. -/
abbrev removeIdBox (X Y : B) {W : B} (t : X ⊗ Y ⟶ W) : (𝟙 X ⊗ₘ 𝟙 Y) ≫ t ≅ t :=
  removeFactor (tensorIdIso X Y) t

/-- `removeIdBox` is the cell of the landed `unitBoxC4R`, `unitBoxC5R` (`(tensorFun B).mapId` then `λ_`), by
definition; so the removal iso of the first and the last word is the landed unit box (`rfl`). -/
theorem removeIdBox_eq_mapId (X Y : B) {W : B} (t : X ⊗ Y ⟶ W) :
    removeIdBox X Y t = whiskerRightIso ((tensorFun B).mapId (X, Y)) t ≪≫ λ_ t :=
  rfl

/-- Nesting a trivial box: `tensorIdNest W (Iso.refl (U_X)) = tensorIdIso W X`. -/
theorem tensorIdNest_refl (W X : B) : tensorIdNest W (Iso.refl (𝟙 X)) = tensorIdIso W X := by
  ext
  have e : ((Iso.refl (𝟙 W)).prod (Iso.refl (𝟙 X))).hom = 𝟙 _ := rfl
  simp only [tensorIdNest, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, e]
  erw [PrelaxFunctor.map₂_id, Category.id_comp]

/-- `⊗` on a pair of identity 2-cells is the identity 2-cell (`map₂_id` at a pair). -/
theorem map₂_id_prod {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorFun B).map₂ (𝟙 f ×ₘ 𝟙 g) = 𝟙 (f ⊗ₘ g) :=
  (tensorFun B).map₂_id (f ×ₘ g)

end Removal

section Bricks

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `blockInterchange (U_X) g`, read backwards, is the unit swap of the box `U_X ⊗ U_Y` past `U_X ⊗ g` through the
unit constraints `ι_{X,Y}`, `ι_{X,Y'}` of `⊗`: `blockInterchange_id_unit` solved for the inverse. -/
theorem blockInterchange_id_left_inv {X Y Y' : B} (g : Y ⟶ Y') :
    (blockInterchange (𝟙 X) g).inv =
      (unitSwapIso ((tensorFun B).mapId (X, Y)) ((tensorFun B).mapId (X, Y')) (𝟙 X ⊗ₘ g)).hom := by
  have h := blockInterchange_id_unit (X := X) g
  rw [← whiskerLeftIso_inv, Iso.inv_comp_eq, Iso.inv_comp_eq, whiskerLeftIso_hom] at h
  rw [← cancel_epi (blockInterchange (𝟙 X) g).hom, Iso.hom_inv_id, unitSwapIso_hom, h]
  simp

/-- **The unit axiom of the right unitor at `X`**: `R_{(U_X)} : (U_X ⊗ U_I) ⊙ R_X ≅ R_X ⊙ U_X` is the unit swap of the
box `U_X ⊗ U_I` past `R_X` through the unit constraint `ι_{X,I}` of `⊗` (Mathlib's `StrongTrans.naturality_id` of
`(runitEquiv B).hom`; the target `Pseudofunctor.id B` has the trivial unit constraint). -/
theorem runitNat_id (X : B) :
    runitNat (𝟙 X) = unitSwapIso ((tensorFun B).mapId (X, unitObj B)) (Iso.refl (𝟙 X)) (runit X) := by
  have h := (runitEquiv B).hom.naturality_id X
  simp only [Pseudofunctor.comp_mapId, Pseudofunctor.id_mapId] at h
  have e : (tensorFun B).map₂Iso ((Bicategory.Prod.sectL B (unitObj B)).mapId X) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (eqToHom rfl) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp, whiskerLeft_id, Category.comp_id] at h
  ext
  rw [unitSwapIso_hom, Iso.refl_inv, whiskerLeft_id, Category.comp_id]
  exact h

/-- `U_W ⊗ −` carries a unit swap to a unit swap: `tlComp₂₂ W` of the swap of `e` past `g` is the swap of the box
`U_W ⊗ e` past `U_W ⊗ g` through the removals `tlWhisk W ι ; ι_{W,X}` (the tensorator axioms, through
`Pseudofunctor.mapComp_conj_unitSwapIso` for `⊗` and the componentwise unit swap of `B × B`). -/
theorem tlComp₂₂_unitSwapIso (W : B) {X X' : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X')
    (g : X ⟶ X') :
    tlComp₂₂ W (unitSwapIso ι ι' g) =
      unitSwapIso (tlWhisk W ι ≪≫ (tensorFun B).mapId (W, X)) (tlWhisk W ι' ≪≫ (tensorFun B).mapId (W, X'))
        (𝟙 W ⊗ₘ g) := by
  have h := Pseudofunctor.mapComp_conj_unitSwapIso (tensorFun B) (Iso.prod (Iso.refl (𝟙 W)) ι)
    (Iso.prod (Iso.refl (𝟙 W)) ι') (𝟙 W ×ₘ g)
  rw [← unitSwapIso_prod, unitSwapIso_refl_refl] at h
  rw [← h]
  ext
  simp only [tlComp₂₂, tensorLeftComp, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp [unitors_inv_equal]) (by simp)

/-- `blockInterchange_id_unit` solved for the interchange, in the form the box-move squares read:
`blockInterchange (U_X) g = ((U_X ⊗ g) ◁ ι_{X,Y'}) ; r ; l⁻¹ ; (ι⁻¹_{X,Y} ▷ (U_X ⊗ g))`, the inverse of the unit swap
of the box `U_X ⊗ U_Y` past `U_X ⊗ g`. -/
theorem blockInterchange_id_unit_hom {X Y Y' : B} (g : Y ⟶ Y') :
    (blockInterchange (𝟙 X) g).hom =
      (𝟙 X ⊗ₘ g) ◁ ((tensorFun B).mapId (X, Y')).hom ≫ (ρ_ (𝟙 X ⊗ₘ g)).hom ≫ (λ_ (𝟙 X ⊗ₘ g)).inv ≫
        ((tensorFun B).mapId (X, Y)).inv ▷ (𝟙 X ⊗ₘ g) := by
  have h := blockInterchange_id_left_inv (X := X) g
  rw [unitSwapIso_hom] at h
  rw [← cancel_epi (blockInterchange (𝟙 X) g).inv, Iso.inv_hom_id, h]
  simp

/-- **The unit case of the block interchange, the identity in the second block**: `blockInterchange f (U_Y) :
(U_X ⊗ U_Y) ⊙ (f ⊗ U_Y) ≅ (f ⊗ U_Y) ⊙ (U_{X'} ⊗ U_Y)` is the unit swap of the box `U_X ⊗ U_Y` past `f ⊗ U_Y` through
the unit constraints `ι_{X,Y}`, `ι_{X',Y}`: `(ι_{X,Y} ▷ (f ⊗ U_Y)) ; l ; r⁻¹ ; ((f ⊗ U_Y) ◁ ι⁻¹_{X',Y})` (the unit axioms
of `⊗` at `(f, U_Y)`, and `l_{U_Y} = r_{U_Y}`). -/
theorem blockInterchange_id_right_hom {X X' Y : B} (f : X ⟶ X') :
    (blockInterchange f (𝟙 Y)).hom =
      ((tensorFun B).mapId (X, Y)).hom ▷ (f ⊗ₘ 𝟙 Y) ≫ (λ_ (f ⊗ₘ 𝟙 Y)).hom ≫ (ρ_ (f ⊗ₘ 𝟙 Y)).inv ≫
        (f ⊗ₘ 𝟙 Y) ◁ ((tensorFun B).mapId (X', Y)).inv := by
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  -- `𝟙 X ×ₘ 𝟙 Y` is `𝟙 (X, Y)` by definition of `B × B`
  erw [(tensorFun B).mapComp_id_left_inv, (tensorFun B).mapComp_id_right_hom]
  simp only [Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  have e : (λ_ (f ×ₘ 𝟙 Y)).inv ≫ ((λ_ f).prod (ρ_ (𝟙 Y))).hom ≫ ((ρ_ f).prod (λ_ (𝟙 Y))).inv ≫
      (ρ_ (f ×ₘ 𝟙 Y)).hom = 𝟙 _ :=
    Prod.ext (by simp) (by simp [unitors_inv_equal])
  simp only [Category.assoc]
  rw [e, PrelaxFunctor.map₂_id, Category.id_comp]

theorem blockInterchange_id_right {X X' Y : B} (f : X ⟶ X') :
    blockInterchange f (𝟙 Y) =
      unitSwapIso ((tensorFun B).mapId (X, Y)) ((tensorFun B).mapId (X', Y)) (f ⊗ₘ 𝟙 Y) := by
  ext
  rw [blockInterchange_id_right_hom, unitSwapIso_hom]

/-- `blockInterchange (U_X) g` is the inverse of the unit swap of the box `U_X ⊗ U_Y` past `U_X ⊗ g`, the removals
written as `tensorIdIso` (the form of the generated removal isos); the backward box moves of the slot programs
(the box after `U_X ⊗ g` carried before it) read this and `unitSwap_removal_inv`. -/
theorem blockInterchange_id_left_hom {X Y Y' : B} (g : Y ⟶ Y') :
    (blockInterchange (𝟙 X) g).hom = (unitSwapIso (tensorIdIso X Y) (tensorIdIso X Y') (𝟙 X ⊗ₘ g)).inv := by
  have h : (blockInterchange (𝟙 X) g).symm = unitSwapIso (tensorIdIso X Y) (tensorIdIso X Y') (𝟙 X ⊗ₘ g) :=
    Iso.ext (blockInterchange_id_left_inv g)
  rw [← Iso.symm_inv, h]

/-- `blockInterchange (U_X) g` read backwards is the unit swap (removals as `tensorIdIso`); the forward box moves
(`(blockInterchange Z g).symm` at `Z = U_A`) read this and `unitSwap_removal`. -/
theorem blockInterchange_id_left_symm {X Y Y' : B} (g : Y ⟶ Y') :
    (blockInterchange (𝟙 X) g).symm = unitSwapIso (tensorIdIso X Y) (tensorIdIso X Y') (𝟙 X ⊗ₘ g) :=
  Iso.ext (blockInterchange_id_left_inv g)

/-- `blockInterchange (U_X) g` as an isomorphism: the inverse unit swap. -/
theorem blockInterchange_id_left_eq {X Y Y' : B} (g : Y ⟶ Y') :
    blockInterchange (𝟙 X) g = (unitSwapIso (tensorIdIso X Y) (tensorIdIso X Y') (𝟙 X ⊗ₘ g)).symm := by
  rw [← blockInterchange_id_left_symm, Iso.symm_symm_eq]

/-- `tlComp₂₂ W` of an inverse rewriting is the inverse of `tlComp₂₂ W` of the rewriting. -/
theorem tlComp₂₂_symm (W : B) {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (h : a ≫ b ≅ a' ≫ b') : tlComp₂₂ W h.symm = (tlComp₂₂ W h).symm := by
  ext
  simp only [tlComp₂₂, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc]

/-- `tlComp₂₂_unitSwapIso` with the removals written as `tensorIdNest` (the form of the generated removal isos):
`U_W ⊗ −` carries the unit swap of `e` past `g` to the unit swap of `U_W ⊗ e` past `U_W ⊗ g`. -/
theorem tlComp₂₂_unitSwapIso' (W : B) {X X' : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X')
    (g : X ⟶ X') :
    tlComp₂₂ W (unitSwapIso ι ι' g) = unitSwapIso (tensorIdNest W ι) (tensorIdNest W ι') (𝟙 W ⊗ₘ g) :=
  tlComp₂₂_unitSwapIso W ι ι' g

/-- **The unit axiom of the inverse right unitor at `X`**: `R•_{(U_X)} : U_X ⊙ R•_X ≅ R•_X ⊙ (U_X ⊗ U_I)` is the unit swap
of the trivial box `U_X` past `R•_X` into the box `U_X ⊗ U_I` through the unit constraint `ι_{X,I}` (Mathlib's
`StrongTrans.naturality_id` of `(runitEquiv B).inv`; the source `Pseudofunctor.id B` has the trivial unit constraint).
The slot step `E*_b` inserted above the top strand past the top box reads it (with `blockInterchange_id_left_symm`
and `unitSwapIso_comp`). -/
theorem runitInvNaturality_id_unit (X : B) :
    runitInvNaturality (𝟙 X) = unitSwapIso (Iso.refl (𝟙 X)) (tensorIdIso X (unitObj B)) (runitInv X) := by
  have h := (runitEquiv B).inv.naturality_id X
  simp only [Pseudofunctor.comp_mapId, Pseudofunctor.id_mapId] at h
  have e : (tensorFun B).map₂Iso ((Bicategory.Prod.sectL B (unitObj B)).mapId X) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (eqToHom rfl) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp, Iso.refl_hom, id_whiskerRight, Category.id_comp] at h
  erw [← whiskerLeftIso_hom, ← Iso.eq_comp_inv, Category.assoc] at h
  ext
  rw [unitSwapIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp]
  exact h

end Bricks

section Bricks2

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- **The unit axiom of the left unitor at `X`**: `L_{(U_X)}` is the unit swap of the box `U_I ⊗ U_X` past `L_X`
through `ι_{I,X}` (`StrongTrans.naturality_id` of `(lunitEquiv B).hom`). -/
theorem lunitNat_id (X : B) :
    lunitNat (𝟙 X) = unitSwapIso ((tensorFun B).mapId (unitObj B, X)) (Iso.refl (𝟙 X)) (lunit X) := by
  have h := (lunitEquiv B).hom.naturality_id X
  simp only [Pseudofunctor.comp_mapId, Pseudofunctor.id_mapId] at h
  have e : (tensorFun B).map₂Iso ((Bicategory.Prod.sectR (unitObj B) B).mapId X) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (eqToHom rfl) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp, whiskerLeft_id, Category.comp_id] at h
  ext
  rw [unitSwapIso_hom, Iso.refl_inv, whiskerLeft_id, Category.comp_id]
  exact h

/-- **The unit axiom of the inverse associator at `(X, Y, Z)`**: `a•_{(U_X, U_Y, U_Z)}` is the unit swap of the box
`U_X ⊗ (U_Y ⊗ U_Z)` past `a•_{X,Y,Z}` into the box `(U_X ⊗ U_Y) ⊗ U_Z`, through the unit constraints of `⊗` at each
depth (`tlWhisk X ι_{Y,Z} ; ι_{X,Y⊗Z}` and `tensorIdLeft X Y U_Z ; ι_{X⊗Y,Z}`): Mathlib's `StrongTrans.naturality_id` of
`(assocEquiv B).inv`, whose endpoints `⊗ ∘ (1 × ⊗)` and `⊗ ∘ (⊗ × 1) ∘ prodAssocInv` have these unit constraints
(`prodAssocInv` is strict). -/
theorem assocInvNat_id_id_id (X Y Z : B) :
    assocInvNat (𝟙 X) (𝟙 Y) (𝟙 Z) =
      unitSwapIso (tlWhisk X ((tensorFun B).mapId (Y, Z)) ≪≫ (tensorFun B).mapId (X, Y ⊗ Z))
        (tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)) (assocInv X Y Z) := by
  have h := (assocEquiv B).inv.naturality_id (X, Y, Z)
  simp only [Pseudofunctor.comp_mapId] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapId (X, Y, Z)) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  ext
  rw [unitSwapIso_hom, ← cancel_mono (assocInv X Y Z ◁ (tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact h

/-- The naturality 2-cell `a•_{(U_X, U_Y, h)}` of `a•` is natural in the 1-cell `h` of the third strand
(`StrongTrans.naturality_naturality` of `(assocEquiv B).inv`; the general form of `DualPair.assocInvNat_natural_snd`). -/
theorem assocInvNat_natural_third (X Y : B) {Z Z' : B} {h h' : Z ⟶ Z'} (θ : h ⟶ h') :
    (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ θ)) ▷ assocInv X Y Z' ≫
        (assocInvNat (𝟙 X) (𝟙 Y) h').hom =
      (assocInvNat (𝟙 X) (𝟙 Y) h).hom ≫ assocInv X Y Z ◁ (tensorFun B).map₂ (𝟙 (𝟙 X ⊗ₘ 𝟙 Y) ×ₘ θ) := by
  have e : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ 𝟙 (𝟙 Y)) = 𝟙 (𝟙 X ⊗ₘ 𝟙 Y) := (tensorFun B).map₂_id (𝟙 X ×ₘ 𝟙 Y)
  have h₀ : (tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ (tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ θ)) ▷ assocInv X Y Z' ≫
        (assocInvNat (𝟙 X) (𝟙 Y) h').hom =
      (assocInvNat (𝟙 X) (𝟙 Y) h).hom ≫
        assocInv X Y Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ 𝟙 (𝟙 Y)) ×ₘ θ) :=
    (assocEquiv B).inv.naturality_naturality (a := (X, Y, Z)) (b := (X, Y, Z'))
      (f := 𝟙 X ×ₘ (𝟙 Y ×ₘ h)) (g := 𝟙 X ×ₘ (𝟙 Y ×ₘ h')) (𝟙 (𝟙 X) ×ₘ (𝟙 (𝟙 Y) ×ₘ θ))
  rw [e] at h₀
  exact h₀

/-- The unit axiom of the inverse associator at an identity box `e ≅ U_R` on the third strand
(`assocInvNat_natural_third` at `ι` and `assocInvNat_id_id_id`): the unit swap of the box `U_{y₁} ⊗ (U_{y₂} ⊗ e)`
past `a•` into `(U_{y₁} ⊗ U_{y₂}) ⊗ e`. -/
theorem assocInvNat_id_id_box (y₁ y₂ : B) {R : B} {e : R ⟶ R} (ι : e ≅ 𝟙 R) :
    assocInvNat (𝟙 y₁) (𝟙 y₂) e =
      unitSwapIso (tlWhisk y₁ (tlWhisk y₂ ι) ≪≫ (tlWhisk y₁ ((tensorFun B).mapId (y₂, R)) ≪≫
          (tensorFun B).mapId (y₁, y₂ ⊗ R)))
        ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁ ⊗ₘ 𝟙 y₂)) ι) ≪≫
          (tensorIdLeft y₁ y₂ (𝟙 R) ≪≫ (tensorFun B).mapId (y₁ ⊗ y₂, R))) (assocInv y₁ y₂ R) := by
  refine unitSwapIso_of_natural _ _ _ _ _ _ ?_
  rw [← assocInvNat_id_id_id]
  exact assocInvNat_natural_third y₁ y₂ ι.hom

/-- The unit case of the block interchange at an identity box `e ≅ U_Y` in the second block
(`blockInterchange_natural_right` and `blockInterchange_id_right`): the unit swap of `U_X ⊗ e` past `f ⊗ U_Y`. -/
theorem blockInterchange_id_right_box {X X' Y : B} (f : X ⟶ X') {e : Y ⟶ Y} (ι : e ≅ 𝟙 Y) :
    blockInterchange f e =
      unitSwapIso (tlWhisk X ι ≪≫ (tensorFun B).mapId (X, Y)) (tlWhisk X' ι ≪≫ (tensorFun B).mapId (X', Y))
        (f ⊗ₘ 𝟙 Y) := by
  refine unitSwapIso_of_natural _ _ _ _ _ _ ?_
  rw [← blockInterchange_id_right]
  exact blockInterchange_natural_right f ι.hom

/-- The unit axiom of the left unitor at an identity box `e ≅ U_R` (`lunitNat_natural`, `lunitNat_id`): the unit
swap of `U_I ⊗ e` past `L_R` into `e`. -/
theorem lunitNat_id_box {R : B} {e : R ⟶ R} (ι : e ≅ 𝟙 R) :
    lunitNat e = unitSwapIso (tlWhisk (unitObj B) ι ≪≫ (tensorFun B).mapId (unitObj B, R)) (ι ≪≫ Iso.refl _)
      (lunit R) := by
  refine unitSwapIso_of_natural _ _ _ _ _ _ ?_
  rw [← lunitNat_id]
  exact DualPair.lunitNat_natural ι.hom

/-- `blockInterchange_id_right_box` in the vocabulary of the removal isos. -/
theorem blockInterchange_id_right_nest {X X' Y : B} (f : X ⟶ X') {e : Y ⟶ Y} (ι : e ≅ 𝟙 Y) :
    blockInterchange f e = unitSwapIso (tensorIdNest X ι) (tensorIdNest X' ι) (f ⊗ₘ 𝟙 Y) :=
  blockInterchange_id_right_box f ι

/-- `blockInterchange_id_left_inv` in the vocabulary of the removal isos. -/
theorem blockInterchange_id_left_inv' {X Y Y' : B} (g : Y ⟶ Y') :
    (blockInterchange (𝟙 X) g).inv =
      (unitSwapIso (tensorIdIso X Y) (tensorIdIso X Y') (𝟙 X ⊗ₘ g)).hom :=
  blockInterchange_id_left_inv g

/-- `runitNat_id` in the vocabulary of the removal isos. -/
theorem runitNat_id' (X : B) :
    runitNat (𝟙 X) = unitSwapIso (tensorIdIso X (unitObj B)) (Iso.refl (𝟙 X)) (runit X) :=
  runitNat_id X

/-- `lunitNat_id` in the vocabulary of the removal isos. -/
theorem lunitNat_id' (X : B) :
    lunitNat (𝟙 X) = unitSwapIso (tensorIdIso (unitObj B) X) (Iso.refl (𝟙 X)) (lunit X) :=
  lunitNat_id X

end Bricks2


section Glue

variable {B : Type u} [Bicategory.{w, v} B]

/-- The glue of the sink bricks: three cells on the three factors of `g₁ ⊙ g₂ ⊙ g₃` (the first whiskered right
by `g₂ ⊙ g₃`, the second and third under `g₁`), composed by `≪⊗≫`, are the explicit nesting with associators that
`unitSwapIso_comp` reads (pure coherence, the cells being atoms). -/
theorem glue₃_coherence {X₁ X₂ X₃ X₄ : B} {e₁ : X₁ ⟶ X₁} {e₂ : X₂ ⟶ X₂} {e₃ : X₃ ⟶ X₃} {e₄ : X₄ ⟶ X₄}
    (g₁ : X₁ ⟶ X₂) (g₂ : X₂ ⟶ X₃) (g₃ : X₃ ⟶ X₄) (σ₁ : e₁ ≫ g₁ ≅ g₁ ≫ e₂) (σ₂ : e₂ ≫ g₂ ≅ g₂ ≫ e₃)
    (σ₃ : e₃ ≫ g₃ ≅ g₃ ≫ e₄) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso σ₁ (g₂ ≫ g₃) ≪⊗≫ whiskerLeftIso g₁ (whiskerRightIso σ₂ g₃) ≪⊗≫
        whiskerLeftIso g₁ (whiskerLeftIso g₂ σ₃) ≪⊗≫ Iso.refl _ :
      e₁ ≫ (g₁ ≫ g₂ ≫ g₃) ≅ (g₁ ≫ g₂ ≫ g₃) ≫ e₄) =
      (α_ e₁ g₁ (g₂ ≫ g₃)).symm ≪≫ whiskerRightIso σ₁ (g₂ ≫ g₃) ≪≫ α_ g₁ e₂ (g₂ ≫ g₃) ≪≫
        whiskerLeftIso g₁ ((α_ e₂ g₂ g₃).symm ≪≫ whiskerRightIso σ₂ g₃ ≪≫ α_ g₂ e₃ g₃ ≪≫
          whiskerLeftIso g₂ σ₃ ≪≫ (α_ g₂ g₃ e₄).symm) ≪≫ (α_ g₁ (g₂ ≫ g₃) e₄).symm := by
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  bicategory

/-- Three unit swaps along the three factors of `g₁ ⊙ g₂ ⊙ g₃`, glued as the sink bricks glue them (`≪⊗≫`), are
the unit swap along the composite (`glue₃_coherence`, then `unitSwapIso_comp` twice). -/
theorem unitSwapIso_glue₃ {X₁ X₂ X₃ X₄ : B} {e₁ : X₁ ⟶ X₁} {e₂ : X₂ ⟶ X₂} {e₃ : X₃ ⟶ X₃} {e₄ : X₄ ⟶ X₄}
    (ι₁ : e₁ ≅ 𝟙 X₁) (ι₂ : e₂ ≅ 𝟙 X₂) (ι₃ : e₃ ≅ 𝟙 X₃) (ι₄ : e₄ ≅ 𝟙 X₄) (g₁ : X₁ ⟶ X₂) (g₂ : X₂ ⟶ X₃)
    (g₃ : X₃ ⟶ X₄) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso (unitSwapIso ι₁ ι₂ g₁) (g₂ ≫ g₃) ≪⊗≫
        whiskerLeftIso g₁ (whiskerRightIso (unitSwapIso ι₂ ι₃ g₂) g₃) ≪⊗≫
        whiskerLeftIso g₁ (whiskerLeftIso g₂ (unitSwapIso ι₃ ι₄ g₃)) ≪⊗≫ Iso.refl _ :
      e₁ ≫ (g₁ ≫ g₂ ≫ g₃) ≅ (g₁ ≫ g₂ ≫ g₃) ≫ e₄) = unitSwapIso ι₁ ι₄ (g₁ ≫ g₂ ≫ g₃) := by
  rw [glue₃_coherence, unitSwapIso_comp, unitSwapIso_comp]

/-- A brick `θ : a ⟶ a' ⊙ b'` opening one factor of a word into two commutes with a 2-cell `ρ` on the rest `r` of
the word (the removal of the identity box there): `whisker_exchange` through the associator of `B`. The matched
steps of shape `1 ↦ 2` (the openings of the triangles, `tlComp₁₂`) are instances: the slot step
`(θ ▷ r) ; a_{a',b',r}` followed by the removal `a' ◁ b' ◁ ρ` equals the removal `a ◁ ρ` followed by the plain step. -/
theorem conjStepRight₁₂ {X Y Z W : B} {a : X ⟶ Z} {a' : X ⟶ Y} {b' : Y ⟶ Z} (θ : a ⟶ a' ≫ b') {r r' : Z ⟶ W}
    (ρ : r ⟶ r') :
    θ ▷ r ≫ (α_ a' b' r).hom ≫ a' ◁ b' ◁ ρ = a ◁ ρ ≫ θ ▷ r' ≫ (α_ a' b' r').hom := by
  rw [← associator_naturality_right, ← whisker_exchange_assoc]

end Glue

section Sink

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The first brick of `sinkBottomPast` at an identity box, `a•_{(U, U, e)} ; (a• ◁ tensorIdLeft y₁ y₂ e)`, in the
vocabulary of the removal isos: the unit swap of `U_{y₁} ⊗ (U_{y₂} ⊗ e)` past `a•` into `U_{y₁⊗y₂} ⊗ e`
(`assocInvNat_id_id_box`, the tensorator cell `tensorIdLeft` absorbed into the removal). -/
theorem assocInvNat_id_id_box' (y₁ y₂ : B) {R : B} {e : R ⟶ R} (ι : e ≅ 𝟙 R) :
    assocInvNat (𝟙 y₁) (𝟙 y₂) e ≪≫ whiskerLeftIso (assocInv y₁ y₂ R) (tensorIdLeft y₁ y₂ e) =
      unitSwapIso (tensorIdNest y₁ (tensorIdNest y₂ ι)) (tensorIdNest (y₁ ⊗ y₂) ι) (assocInv y₁ y₂ R) := by
  rw [assocInvNat_id_id_box y₁ y₂ ι]
  have ha : (tlWhisk y₁ (tlWhisk y₂ ι)).hom ≫ (tlWhisk y₁ ((tensorFun B).mapId (y₂, R))).hom ≫
      ((tensorFun B).mapId (y₁, y₂ ⊗ R)).hom = (tensorIdNest y₁ (tensorIdNest y₂ ι)).hom := by
    simp only [tensorIdNest, tensorIdIso, tlWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom,
      ← PrelaxFunctor.map₂_comp_assoc]
    congr 2
    exact Prod.ext (by simp) (by simp)
  have hb : ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 y₁ ⊗ₘ 𝟙 y₂)) ι) ≪≫
      (tensorIdLeft y₁ y₂ (𝟙 R) ≪≫ (tensorFun B).mapId (y₁ ⊗ y₂, R))).inv ≫ (tensorIdLeft y₁ y₂ e).hom =
      (tensorIdNest (y₁ ⊗ y₂) ι).inv := by
    simp only [Iso.trans_inv, tensorIdNest, tensorIdIso, tensorIdLeft, PrelaxFunctor.map₂Iso_hom,
      PrelaxFunctor.map₂Iso_inv, Category.assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext (by simp) (by simp)
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, unitSwapIso_hom, Category.assoc, ← whiskerLeft_comp]
  rw [ha, hb]

/-- `lunitNat_id_box` in the vocabulary of the removal isos. -/
theorem lunitNat_id_box' {R : B} {e : R ⟶ R} (ι : e ≅ 𝟙 R) :
    lunitNat e = unitSwapIso (tensorIdNest (unitObj B) ι) ι (lunit R) := by
  rw [lunitNat_id_box, Iso.trans_refl]
  rfl

/-- **The sink past an identity box**: `sinkBottomPast F e` for `ι : e ≅ U_R` is the unit swap of the box
`U_{y₁} ⊗ (U_{y₂} ⊗ e)` past the sink `a• ⊙ (F ⊗ U_R) ⊙ L_R` into `e` (the three bricks of `sinkBottomPast` at the
identity box, `assocInvNat_id_id_box'`, `blockInterchange_id_right_nest`, `lunitNat_id_box'`, glued by
`unitSwapIso_glue₃`). -/
theorem sinkBottomPast_id_box {R y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {e : R ⟶ R} (ι : e ≅ 𝟙 R) :
    sinkBottomPast F e =
      unitSwapIso (tensorIdNest y₁ (tensorIdNest y₂ ι)) ι (assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R) := by
  rw [sinkBottomPast, assocInvNat_id_id_box' y₁ y₂ ι, blockInterchange_id_right_nest F ι, lunitNat_id_box' ι,
    unitSwapIso_glue₃]

end Sink

section AssocBricks

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- The naturality cell `a•_{(f,g,h)}` of `a•` is natural in the three 2-cells (`StrongTrans.naturality_naturality`
of `(assocEquiv B).inv`). -/
theorem assocInvNat_natural {X X' Y Y' Z Z' : B} {f f₁ : X ⟶ X'} {g g₁ : Y ⟶ Y'} {h h₁ : Z ⟶ Z'} (α : f ⟶ f₁)
    (β : g ⟶ g₁) (γ : h ⟶ h₁) :
    (tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (β ×ₘ γ)) ▷ assocInv X' Y' Z' ≫ (assocInvNat f₁ g₁ h₁).hom =
      (assocInvNat f g h).hom ≫ assocInv X Y Z ◁ (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ β) ×ₘ γ) :=
  (assocEquiv B).inv.naturality_naturality (a := (X, Y, Z)) (b := (X', Y', Z')) (f := f ×ₘ (g ×ₘ h))
    (g := f₁ ×ₘ (g₁ ×ₘ h₁)) (α ×ₘ (β ×ₘ γ))

/-- The nested unit constraint of a right-bracketed identity box, in the two orders of composition. -/
theorem nestRight_eq {X Y Z : B} {e : X ⟶ X} {f : Y ⟶ Y} {g : Z ⟶ Z} (ι : e ≅ 𝟙 X) (κ : f ≅ 𝟙 Y) (μ : g ≅ 𝟙 Z) :
    (tensorFun B).map₂Iso (Iso.prod ι ((tensorFun B).map₂Iso (Iso.prod κ μ))) ≪≫
        (tlWhisk X ((tensorFun B).mapId (Y, Z)) ≪≫ (tensorFun B).mapId (X, Y ⊗ Z)) =
      (tensorFun B).map₂Iso (Iso.prod ι ((tensorFun B).map₂Iso (Iso.prod κ μ) ≪≫ (tensorFun B).mapId (Y, Z))) ≪≫
        (tensorFun B).mapId (X, Y ⊗ Z) := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) rfl

/-- The nested unit constraint of a left-bracketed identity box, in the two orders of composition. -/
theorem nestLeft_eq {X Y Z : B} {e : X ⟶ X} {f : Y ⟶ Y} {g : Z ⟶ Z} (ι : e ≅ 𝟙 X) (κ : f ≅ 𝟙 Y) (μ : g ≅ 𝟙 Z) :
    (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod ι κ)) μ) ≪≫
        (tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z)) =
      (tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod ι κ) ≪≫ (tensorFun B).mapId (X, Y)) μ) ≪≫
        (tensorFun B).mapId (X ⊗ Y, Z) := by
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, tensorIdLeft]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext rfl (by simp)

/-- **The unit axiom of `a•` at three identity boxes** `e ≅ U_X`, `f ≅ U_Y`, `g ≅ U_Z`: `a•_{(e,f,g)}` is the unit swap
of the box `e ⊗ (f ⊗ g)` past `a•_{X,Y,Z}` into `(e ⊗ f) ⊗ g`, through the nested unit constraints
(`assocInvNat_natural` at `(ι, κ, μ)` and `assocInvNat_id_id_id`). -/
theorem assocInvNat_box {X Y Z : B} {e : X ⟶ X} {f : Y ⟶ Y} {g : Z ⟶ Z} (ι : e ≅ 𝟙 X) (κ : f ≅ 𝟙 Y)
    (μ : g ≅ 𝟙 Z) :
    assocInvNat e f g =
      unitSwapIso
        ((tensorFun B).map₂Iso (Iso.prod ι ((tensorFun B).map₂Iso (Iso.prod κ μ) ≪≫ (tensorFun B).mapId (Y, Z))) ≪≫
          (tensorFun B).mapId (X, Y ⊗ Z))
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod ι κ) ≪≫ (tensorFun B).mapId (X, Y)) μ) ≪≫
          (tensorFun B).mapId (X ⊗ Y, Z)) (assocInv X Y Z) := by
  rw [← nestRight_eq, ← nestLeft_eq]
  refine unitSwapIso_of_natural _ _ _ _ _ _ ?_
  rw [← assocInvNat_id_id_id]
  exact assocInvNat_natural ι.hom κ.hom μ.hom

/-- **The unit axiom of the associator at `(X, Y, Z)`**: `a_{(U_X, U_Y, U_Z)}` is the unit swap of the box
`(U_X ⊗ U_Y) ⊗ U_Z` past `a_{X,Y,Z}` into `U_X ⊗ (U_Y ⊗ U_Z)` through the unit constraints of `⊗` at each depth
(Mathlib's `StrongTrans.naturality_id` of `(assocEquiv B).hom`; the mirror of `assocInvNat_id_id_id`). -/
theorem assocNat_id_id_id (X Y Z : B) :
    assocNat (𝟙 X) (𝟙 Y) (𝟙 Z) =
      unitSwapIso (tensorIdLeft X Y (𝟙 Z) ≪≫ (tensorFun B).mapId (X ⊗ Y, Z))
        (tlWhisk X ((tensorFun B).mapId (Y, Z)) ≪≫ (tensorFun B).mapId (X, Y ⊗ Z)) (assoc X Y Z) := by
  have h := (assocEquiv B).hom.naturality_id (X, Y, Z)
  simp only [Pseudofunctor.comp_mapId] at h
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapId (X, Y, Z)) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at h
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at h
  ext
  rw [unitSwapIso_hom, ← cancel_mono (assoc X Y Z ◁
    (tlWhisk X ((tensorFun B).mapId (Y, Z)) ≪≫ (tensorFun B).mapId (X, Y ⊗ Z)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact h

/-- The naturality cell `a_{(f,g,h)}` of `a` is natural in the three 2-cells (`StrongTrans.naturality_naturality`
of `(assocEquiv B).hom`). -/
theorem assocNat_natural {X X' Y Y' Z Z' : B} {f f₁ : X ⟶ X'} {g g₁ : Y ⟶ Y'} {h h₁ : Z ⟶ Z'} (α : f ⟶ f₁)
    (β : g ⟶ g₁) (γ : h ⟶ h₁) :
    (tensorFun B).map₂ ((tensorFun B).map₂ (α ×ₘ β) ×ₘ γ) ▷ assoc X' Y' Z' ≫ (assocNat f₁ g₁ h₁).hom =
      (assocNat f g h).hom ≫ assoc X Y Z ◁ (tensorFun B).map₂ (α ×ₘ (tensorFun B).map₂ (β ×ₘ γ)) :=
  (assocEquiv B).hom.naturality_naturality (a := (X, Y, Z)) (b := (X', Y', Z')) (f := f ×ₘ (g ×ₘ h))
    (g := f₁ ×ₘ (g₁ ×ₘ h₁)) (α ×ₘ (β ×ₘ γ))

/-- **The unit axiom of `a` at three identity boxes**: `a_{(e,f,g)}` is the unit swap of `(e ⊗ f) ⊗ g` past `a_{X,Y,Z}`
into `e ⊗ (f ⊗ g)` through the nested unit constraints (`assocNat_natural` at `(ι, κ, μ)`, `assocNat_id_id_id`). -/
theorem assocNat_box {X Y Z : B} {e : X ⟶ X} {f : Y ⟶ Y} {g : Z ⟶ Z} (ι : e ≅ 𝟙 X) (κ : f ≅ 𝟙 Y) (μ : g ≅ 𝟙 Z) :
    assocNat e f g =
      unitSwapIso
        ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod ι κ) ≪≫ (tensorFun B).mapId (X, Y)) μ) ≪≫
          (tensorFun B).mapId (X ⊗ Y, Z))
        ((tensorFun B).map₂Iso (Iso.prod ι ((tensorFun B).map₂Iso (Iso.prod κ μ) ≪≫ (tensorFun B).mapId (Y, Z))) ≪≫
          (tensorFun B).mapId (X, Y ⊗ Z)) (assoc X Y Z) := by
  rw [← nestRight_eq, ← nestLeft_eq]
  refine unitSwapIso_of_natural _ _ _ _ _ _ ?_
  rw [← assocNat_id_id_id]
  exact assocNat_natural ι.hom κ.hom μ.hom

end AssocBricks

section Conversions

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `U_W ⊗ −` on isomorphisms is functorial. -/
theorem tlWhisk_trans (W : B) {X Y : B} {f g h : X ⟶ Y} (α : f ≅ g) (β : g ≅ h) :
    tlWhisk W (α ≪≫ β) = tlWhisk W α ≪≫ tlWhisk W β := by
  ext
  simp only [tlWhisk, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- `U_W ⊗ −` on the inverse isomorphism. -/
theorem tlWhisk_symm (W : B) {X Y : B} {f g : X ⟶ Y} (α : f ≅ g) : tlWhisk W α.symm = (tlWhisk W α).symm :=
  Iso.ext rfl

/-- `U_W ⊗ −` on the identity isomorphism. -/
theorem tlWhisk_refl (W : B) {X Y : B} (f : X ⟶ Y) : tlWhisk W (Iso.refl f) = Iso.refl (𝟙 W ⊗ₘ f) :=
  Iso.ext ((tensorFun B).map₂_id (𝟙 W ×ₘ f))

/-- The nested removal at a trivial inner removal, in the `mapId` form the generated cells carry. -/
theorem tensorIdNest_refl' (W X : B) : tensorIdNest W (Iso.refl (𝟙 X)) = (tensorFun B).mapId (W, X) :=
  tensorIdNest_refl W X

/-- The inverse of a nested removal, in the form the generated conversion cells carry:
`(tensorIdNest W μ)⁻¹ = ι⁻¹_{W,Y} ; (U_W ⊗ μ⁻¹)`. -/
theorem tensorIdNest_symm_eq (W : B) {Y : B} {e : Y ⟶ Y} (μ : e ≅ 𝟙 Y) :
    (tensorIdNest W μ).symm = ((tensorFun B).mapId (W, Y)).symm ≪≫ tlWhisk W μ.symm := by
  ext
  simp [tensorIdNest, tensorIdIso, tlWhisk]

/-- A nested removal absorbs a conversion of its box: `(U_W ⊗ ψ) ; tensorIdNest W ν = tensorIdNest W (ψ ; ν)`. -/
theorem tlWhisk_trans_tensorIdNest (W : B) {Y : B} {e₀ e : Y ⟶ Y} (ψ : e₀ ≅ e) (ν : e ≅ 𝟙 Y) :
    tlWhisk W ψ ≪≫ tensorIdNest W ν = tensorIdNest W (ψ ≪≫ ν) := by
  show tlWhisk W ψ ≪≫ (tlWhisk W ν ≪≫ tensorIdIso W Y) = tlWhisk W (ψ ≪≫ ν) ≪≫ tensorIdIso W Y
  rw [← Iso.trans_assoc, ← tlWhisk_trans]

/-- The conversion of a box to the strand-wise form, followed by the strand-wise removal, is the removal of the
box: `(U_W ⊗ μ⁻¹) ; tensorIdNest W μ = ι_{W,Y}` (as `tensorIdIso W Y`). -/
theorem tlWhisk_symm_trans_tensorIdNest (W : B) {Y : B} {e : Y ⟶ Y} (μ : e ≅ 𝟙 Y) :
    tlWhisk W μ.symm ≪≫ tensorIdNest W μ = tensorIdIso W Y := by
  rw [tlWhisk_trans_tensorIdNest, Iso.symm_self_id]
  exact tensorIdNest_refl W Y

/-- `tlWhisk_symm_trans_tensorIdNest` with the conversion written as the generated cells write it at `Z = U_X`,
`⊗(𝟙 (U_W), μ⁻¹)`. -/
theorem map₂Iso_prod_refl_symm_trans_tensorIdNest (W : B) {Y : B} {e : Y ⟶ Y} (μ : e ≅ 𝟙 Y) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) μ.symm) ≪≫ tensorIdNest W μ = tensorIdIso W Y :=
  tlWhisk_symm_trans_tensorIdNest W μ

/-- The nested removal, folded from the form `Obj.homIdIso` unfolds to. -/
theorem tensorIdNest_eq (W : B) {Y : B} {e : Y ⟶ Y} (μ : e ≅ 𝟙 Y) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) μ) ≪≫ (tensorFun B).mapId (W, Y) = tensorIdNest W μ :=
  rfl

end Conversions

section Generic4

variable {B : Type u} [Bicategory.{w, v} B]

/-- A unit swap read backwards and conjugated by conversions of the two boxes (the shape of the generated bricks
that carry the box across a crossing: convert, transport backwards, convert back). -/
theorem unitSwapIso_symm_conj {X X' : B} {e₀ e : X ⟶ X} {e₀' e' : X' ⟶ X'} (φ : e₀ ≅ e) (ι : e ≅ 𝟙 X)
    (φ' : e₀' ≅ e') (ι' : e' ≅ 𝟙 X') (g : X ⟶ X') :
    whiskerLeftIso g φ' ≪≫ (unitSwapIso ι ι' g).symm ≪≫ whiskerRightIso φ.symm g =
      (unitSwapIso (φ ≪≫ ι) (φ' ≪≫ ι') g).symm := by
  ext
  simp [unitSwapIso_inv]

end Generic4

section SquarePaste

variable {B : Type u} [Bicategory.{w, v} B]

/-- The vertical pasting of two squares `σ : a ⊙ w' ≅ w ⊙ a'`, `τ : b ⊙ w'' ≅ w' ⊙ b'` along the common edge `w'` into
`(a ⊙ b) ⊙ w'' ≅ w ⊙ (a' ⊙ b')`, with the associators of `B`: the shape of a pseudonaturality cell at a composite. -/
def squarePaste {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    (a ≫ b) ≫ w'' ≅ w ≫ (a' ≫ b') :=
  α_ a b w'' ≪≫ whiskerLeftIso a τ ≪≫ (α_ a w' b').symm ≪≫ whiskerRightIso σ b' ≪≫ α_ w a' b'

theorem squarePaste_hom {X X' X'' Y Y' Y'' : B} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'} {b' : Y' ⟶ Y''}
    {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    (squarePaste σ τ).hom =
      (α_ a b w'').hom ≫ a ◁ τ.hom ≫ (α_ a w' b').inv ≫ σ.hom ▷ b' ≫ (α_ w a' b').hom := by
  simp [squarePaste]

/-- Pasting is compatible with the horizontal composition of squares: the pasting along `u ⊙ v` of the two transports
is the horizontal composite of the pastings along `u` and along `v`, the middle comparison `c₂` cancelling; one
`whisker_exchange` (the two transports along `u` and `v` act on disjoint factors) and coherence. -/
theorem squarePaste_hcomp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ : B} {E₁ : X₁ ⟶ Z₁} {a₁ : X₁ ⟶ Y₁} {b₁ : Y₁ ⟶ Z₁}
    {E₂ : X₂ ⟶ Z₂} {a₂ : X₂ ⟶ Y₂} {b₂ : Y₂ ⟶ Z₂} {E₃ : X₃ ⟶ Z₃} {a₃ : X₃ ⟶ Y₃} {b₃ : Y₃ ⟶ Z₃}
    (c₁ : E₁ ≅ a₁ ≫ b₁) (c₂ : E₂ ≅ a₂ ≫ b₂) (c₃ : E₃ ≅ a₃ ≫ b₃) {u : X₁ ⟶ X₂} {u' : Y₁ ⟶ Y₂} {u'' : Z₁ ⟶ Z₂}
    {v : X₂ ⟶ X₃} {v' : Y₂ ⟶ Y₃} {v'' : Z₂ ⟶ Z₃} (σu : a₁ ≫ u' ≅ u ≫ a₂) (τu : b₁ ≫ u'' ≅ u' ≫ b₂)
    (σv : a₂ ≫ v' ≅ v ≫ a₃) (τv : b₂ ≫ v'' ≅ v' ≫ b₃) :
    (α_ E₁ u'' v'').symm ≪≫
        whiskerRightIso (whiskerRightIso c₁ u'' ≪≫ squarePaste σu τu ≪≫ whiskerLeftIso u c₂.symm) v'' ≪≫
        α_ u E₂ v'' ≪≫ whiskerLeftIso u (whiskerRightIso c₂ v'' ≪≫ squarePaste σv τv ≪≫ whiskerLeftIso v c₃.symm) ≪≫
        (α_ u v E₃).symm =
      whiskerRightIso c₁ (u'' ≫ v'') ≪≫
        squarePaste ((α_ a₁ u' v').symm ≪≫ whiskerRightIso σu v' ≪≫ α_ u a₂ v' ≪≫ whiskerLeftIso u σv ≪≫
            (α_ u v a₃).symm)
          ((α_ b₁ u'' v'').symm ≪≫ whiskerRightIso τu v'' ≪≫ α_ u' b₂ v'' ≪≫ whiskerLeftIso u' τv ≪≫
            (α_ u' v' b₃).symm) ≪≫
        whiskerLeftIso (u ≫ v) c₃.symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, whiskerLeft_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ c₁.hom ▷ (u'' ≫ v'') ⊗≫ a₁ ◁ τu.hom ▷ v'' ⊗≫
        (σu.hom ▷ (b₂ ≫ v'') ≫ (u ≫ a₂) ◁ τv.hom) ⊗≫ u ◁ σv.hom ▷ b₃ ⊗≫ (u ≫ v) ◁ c₃.inv := by
        bicategory
    _ = 𝟙 _ ⊗≫ c₁.hom ▷ (u'' ≫ v'') ⊗≫ a₁ ◁ τu.hom ▷ v'' ⊗≫
        ((a₁ ≫ u') ◁ τv.hom ≫ σu.hom ▷ (v' ≫ b₃)) ⊗≫ u ◁ σv.hom ▷ b₃ ⊗≫ (u ≫ v) ◁ c₃.inv := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- The pasting of the two trivial squares `r ; l⁻¹` along the identity, conjugated by a comparison `c : E ≅ e ⊙ e₂`,
is the trivial square of `E` (the `id` case of `Word.transport_comp` in generic form). -/
theorem squarePaste_unit {X Y Z : B} {E : X ⟶ Z} {e : X ⟶ Y} {e₂ : Y ⟶ Z} (c : E ≅ e ≫ e₂) :
    whiskerRightIso c (𝟙 Z) ≪≫ squarePaste (ρ_ e ≪≫ (λ_ e).symm) (ρ_ e₂ ≪≫ (λ_ e₂).symm) ≪≫
        whiskerLeftIso (𝟙 X) c.symm = ρ_ E ≪≫ (λ_ E).symm := by
  ext
  simp only [squarePaste_hom, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  have h : (ρ_ (e ≫ e₂)).inv ≫ (α_ e e₂ (𝟙 Z)).hom ≫ e ◁ (ρ_ e₂).hom ≫ e ◁ (λ_ e₂).inv ≫ (α_ e (𝟙 Y) e₂).inv ≫
      (ρ_ e).hom ▷ e₂ ≫ (λ_ e).inv ▷ e₂ ≫ (α_ (𝟙 X) e e₂).hom ≫ (λ_ (e ≫ e₂)).hom = 𝟙 _ := by
    bicategory
  rw [show c.hom ▷ 𝟙 Z = (ρ_ E).hom ≫ c.hom ≫ (ρ_ (e ≫ e₂)).inv by simp,
    show 𝟙 X ◁ c.inv = (λ_ (e ≫ e₂)).hom ≫ c.inv ≫ (λ_ E).inv by simp]
  simp only [Category.assoc]
  slice_lhs 3 11 => rw [h]
  simp

/-- In `B × B`, pasting is componentwise. -/
theorem squarePaste_prod {X₁ X₁' X₁'' Y₁ Y₁' Y₁'' X₂ X₂' X₂'' Y₂ Y₂' Y₂'' : B}
    {a₁ : X₁ ⟶ X₁'} {b₁ : X₁' ⟶ X₁''} {a₁' : Y₁ ⟶ Y₁'} {b₁' : Y₁' ⟶ Y₁''} {w₁ : X₁ ⟶ Y₁} {w₁' : X₁' ⟶ Y₁'}
    {w₁'' : X₁'' ⟶ Y₁''} (σ₁ : a₁ ≫ w₁' ≅ w₁ ≫ a₁') (τ₁ : b₁ ≫ w₁'' ≅ w₁' ≫ b₁')
    {a₂ : X₂ ⟶ X₂'} {b₂ : X₂' ⟶ X₂''} {a₂' : Y₂ ⟶ Y₂'} {b₂' : Y₂' ⟶ Y₂''} {w₂ : X₂ ⟶ Y₂} {w₂' : X₂' ⟶ Y₂'}
    {w₂'' : X₂'' ⟶ Y₂''} (σ₂ : a₂ ≫ w₂' ≅ w₂ ≫ a₂') (τ₂ : b₂ ≫ w₂'' ≅ w₂' ≫ b₂') :
    (Iso.prod (squarePaste σ₁ τ₁) (squarePaste σ₂ τ₂) :
        ((a₁ ×ₘ a₂) ≫ (b₁ ×ₘ b₂)) ≫ (w₁'' ×ₘ w₂'') ≅ (w₁ ×ₘ w₂) ≫ ((a₁' ×ₘ a₂') ≫ (b₁' ×ₘ b₂'))) =
      @squarePaste (B × B) _ (X₁, X₂) (X₁', X₂') (X₁'', X₂'') (Y₁, Y₂) (Y₁', Y₂') (Y₁'', Y₂'') (a₁ ×ₘ a₂) (b₁ ×ₘ b₂)
        (a₁' ×ₘ a₂') (b₁' ×ₘ b₂') (w₁ ×ₘ w₂) (w₁' ×ₘ w₂') (w₁'' ×ₘ w₂'') (Iso.prod σ₁ σ₂) (Iso.prod τ₁ τ₂) :=
  Iso.ext (Prod.ext rfl rfl)

/-- In `B × B`, a pair of conjugated squares is the conjugated pair of squares. -/
theorem prod_conj {X₁ X₁' X₁'' Y₁ Y₁' Y₁'' X₂ X₂' X₂'' Y₂ Y₂' Y₂'' : B}
    {E₁ : X₁ ⟶ X₁''} {a₁ : X₁ ⟶ X₁'} {b₁ : X₁' ⟶ X₁''} {E₁' : Y₁ ⟶ Y₁''} {a₁' : Y₁ ⟶ Y₁'} {b₁' : Y₁' ⟶ Y₁''}
    {w₁ : X₁ ⟶ Y₁} {w₁'' : X₁'' ⟶ Y₁''} (c₁ : E₁ ≅ a₁ ≫ b₁) (c₁' : E₁' ≅ a₁' ≫ b₁')
    (ξ₁ : (a₁ ≫ b₁) ≫ w₁'' ≅ w₁ ≫ (a₁' ≫ b₁'))
    {E₂ : X₂ ⟶ X₂''} {a₂ : X₂ ⟶ X₂'} {b₂ : X₂' ⟶ X₂''} {E₂' : Y₂ ⟶ Y₂''} {a₂' : Y₂ ⟶ Y₂'} {b₂' : Y₂' ⟶ Y₂''}
    {w₂ : X₂ ⟶ Y₂} {w₂'' : X₂'' ⟶ Y₂''} (c₂ : E₂ ≅ a₂ ≫ b₂) (c₂' : E₂' ≅ a₂' ≫ b₂')
    (ξ₂ : (a₂ ≫ b₂) ≫ w₂'' ≅ w₂ ≫ (a₂' ≫ b₂')) :
    (Iso.prod (whiskerRightIso c₁ w₁'' ≪≫ ξ₁ ≪≫ whiskerLeftIso w₁ c₁'.symm)
        (whiskerRightIso c₂ w₂'' ≪≫ ξ₂ ≪≫ whiskerLeftIso w₂ c₂'.symm) :
        (E₁ ×ₘ E₂) ≫ (w₁'' ×ₘ w₂'') ≅ (w₁ ×ₘ w₂) ≫ (E₁' ×ₘ E₂')) =
      whiskerRightIso (B := B × B) (Iso.prod c₁ c₂) (w₁'' ×ₘ w₂'') ≪≫
        (Iso.prod ξ₁ ξ₂ : ((a₁ ×ₘ a₂) ≫ (b₁ ×ₘ b₂)) ≫ (w₁'' ×ₘ w₂'') ≅ (w₁ ×ₘ w₂) ≫ ((a₁' ×ₘ a₂') ≫ (b₁' ×ₘ b₂'))) ≪≫
        whiskerLeftIso (B := B × B) (w₁ ×ₘ w₂) (Iso.prod c₁' c₂').symm :=
  Iso.ext (Prod.ext rfl rfl)

/-- Pasting along a horizontal composite of two letters, without comparisons: `squarePaste_hcomp` at the identity
comparisons. -/
theorem squarePaste_hcomp_refl {X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ : B} {a₁ : X₁ ⟶ Y₁} {b₁ : Y₁ ⟶ Z₁} {a₂ : X₂ ⟶ Y₂}
    {b₂ : Y₂ ⟶ Z₂} {a₃ : X₃ ⟶ Y₃} {b₃ : Y₃ ⟶ Z₃} {u : X₁ ⟶ X₂} {u' : Y₁ ⟶ Y₂} {u'' : Z₁ ⟶ Z₂} {v : X₂ ⟶ X₃}
    {v' : Y₂ ⟶ Y₃} {v'' : Z₂ ⟶ Z₃} (σu : a₁ ≫ u' ≅ u ≫ a₂) (τu : b₁ ≫ u'' ≅ u' ≫ b₂) (σv : a₂ ≫ v' ≅ v ≫ a₃)
    (τv : b₂ ≫ v'' ≅ v' ≫ b₃) :
    (α_ (a₁ ≫ b₁) u'' v'').symm ≪≫ whiskerRightIso (squarePaste σu τu) v'' ≪≫ α_ u (a₂ ≫ b₂) v'' ≪≫
        whiskerLeftIso u (squarePaste σv τv) ≪≫ (α_ u v (a₃ ≫ b₃)).symm =
      squarePaste ((α_ a₁ u' v').symm ≪≫ whiskerRightIso σu v' ≪≫ α_ u a₂ v' ≪≫ whiskerLeftIso u σv ≪≫
          (α_ u v a₃).symm)
        ((α_ b₁ u'' v'').symm ≪≫ whiskerRightIso τu v'' ≪≫ α_ u' b₂ v'' ≪≫ whiskerLeftIso u' τv ≪≫
          (α_ u' v' b₃).symm) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ a₁ ◁ τu.hom ▷ v'' ⊗≫ (σu.hom ▷ (b₂ ≫ v'') ≫ (u ≫ a₂) ◁ τv.hom) ⊗≫ u ◁ σv.hom ▷ b₃ ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ a₁ ◁ τu.hom ▷ v'' ⊗≫ ((a₁ ≫ u') ◁ τv.hom ≫ σu.hom ▷ (v' ≫ b₃)) ⊗≫ u ◁ σv.hom ▷ b₃ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- **Two events pass a composite of two letters in either order if they pass each letter in either order**: with
the squares `σ`, `τ` of the two events across the two letters in the four states (the second event idle / advanced),
the interchanges `I₁`, `I₂`, `I₃` of the two events at the three positions, and the letter commutations `h₁`, `h₂`,
the commutation along the composite follows (`squarePaste_hcomp_refl`, the middle interchange `I₂` cancelling). -/
theorem squarePaste_hcomp_conj {X₁ X₁f X₁g X₁fg X₂ X₂f X₂g X₂fg X₃ X₃f X₃g X₃fg : B}
    {w₁ : X₁ ⟶ X₂} {w₁f : X₁f ⟶ X₂f} {w₁g : X₁g ⟶ X₂g} {w₁fg : X₁fg ⟶ X₂fg}
    {w₂ : X₂ ⟶ X₃} {w₂f : X₂f ⟶ X₃f} {w₂g : X₂g ⟶ X₃g} {w₂fg : X₂fg ⟶ X₃fg}
    {a₁ : X₁ ⟶ X₁f} {a₁' : X₁g ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg}
    {a₂ : X₂ ⟶ X₂f} {a₂' : X₂g ⟶ X₂fg} {b₂ : X₂ ⟶ X₂g} {b₂' : X₂f ⟶ X₂fg}
    {a₃ : X₃ ⟶ X₃f} {a₃' : X₃g ⟶ X₃fg} {b₃ : X₃ ⟶ X₃g} {b₃' : X₃f ⟶ X₃fg}
    (σ₁ : a₁ ≫ w₁f ≅ w₁ ≫ a₂) (σ₁' : a₁' ≫ w₁fg ≅ w₁g ≫ a₂') (τ₁ : b₁ ≫ w₁g ≅ w₁ ≫ b₂) (τ₁' : b₁' ≫ w₁fg ≅ w₁f ≫ b₂')
    (σ₂ : a₂ ≫ w₂f ≅ w₂ ≫ a₃) (σ₂' : a₂' ≫ w₂fg ≅ w₂g ≫ a₃') (τ₂ : b₂ ≫ w₂g ≅ w₂ ≫ b₃) (τ₂' : b₂' ≫ w₂fg ≅ w₂f ≫ b₃')
    (I₁ : a₁ ≫ b₁' ≅ b₁ ≫ a₁') (I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂') (I₃ : a₃ ≫ b₃' ≅ b₃ ≫ a₃')
    (h₁ : whiskerRightIso I₁.symm w₁fg ≪≫ squarePaste σ₁ τ₁' = squarePaste τ₁ σ₁' ≪≫ whiskerLeftIso w₁ I₂.symm)
    (h₂ : whiskerRightIso I₂.symm w₂fg ≪≫ squarePaste σ₂ τ₂' = squarePaste τ₂ σ₂' ≪≫ whiskerLeftIso w₂ I₃.symm) :
    whiskerRightIso I₁.symm (w₁fg ≫ w₂fg) ≪≫
        squarePaste ((α_ a₁ w₁f w₂f).symm ≪≫ whiskerRightIso σ₁ w₂f ≪≫ α_ w₁ a₂ w₂f ≪≫ whiskerLeftIso w₁ σ₂ ≪≫
            (α_ w₁ w₂ a₃).symm)
          ((α_ b₁' w₁fg w₂fg).symm ≪≫ whiskerRightIso τ₁' w₂fg ≪≫ α_ w₁f b₂' w₂fg ≪≫ whiskerLeftIso w₁f τ₂' ≪≫
            (α_ w₁f w₂f b₃').symm) =
      squarePaste ((α_ b₁ w₁g w₂g).symm ≪≫ whiskerRightIso τ₁ w₂g ≪≫ α_ w₁ b₂ w₂g ≪≫ whiskerLeftIso w₁ τ₂ ≪≫
            (α_ w₁ w₂ b₃).symm)
          ((α_ a₁' w₁fg w₂fg).symm ≪≫ whiskerRightIso σ₁' w₂fg ≪≫ α_ w₁g a₂' w₂fg ≪≫ whiskerLeftIso w₁g σ₂' ≪≫
            (α_ w₁g w₂g a₃').symm) ≪≫
        whiskerLeftIso (w₁ ≫ w₂) I₃.symm := by
  have e₁ : squarePaste σ₁ τ₁' = whiskerRightIso I₁ w₁fg ≪≫ squarePaste τ₁ σ₁' ≪≫ whiskerLeftIso w₁ I₂.symm := by
    rw [← h₁]; ext; simp
  have e₂ : squarePaste σ₂ τ₂' = whiskerRightIso I₂ w₂fg ≪≫ squarePaste τ₂ σ₂' ≪≫ whiskerLeftIso w₂ I₃.symm := by
    rw [← h₂]; ext; simp
  rw [← squarePaste_hcomp_refl, ← squarePaste_hcomp_refl, e₁, e₂]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, id_whiskerRight, Category.id_comp, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id,
    Category.id_comp]
  bicategory

end SquarePaste

section PseudofunctorSquares

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] (F : C ⥤ᵖ D)

/-- The associator axiom of a pseudofunctor, inverted. -/
theorem Pseudofunctor.map₂_associator_inv {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    F.map₂ (α_ f g h).inv = (F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom ≫
      (α_ (F.map f) (F.map g) (F.map h)).inv ≫ (F.mapComp f g).inv ▷ F.map h ≫ (F.mapComp (f ≫ g) h).inv := by
  rw [← cancel_epi (F.map₂ (α_ f g h).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id, PrelaxFunctor.map₂_id,
    F.map₂_associator]
  simp

/-- A pseudofunctor carries a pasting of squares to the pasting of the carried squares, through its tensorators:
`χ⁻¹ ; F(squarePaste σ τ) ; χ = (χ_{a,b} ▷ F w'') ; squarePaste (χ⁻¹ ; F σ ; χ) (χ⁻¹ ; F τ ; χ) ; (F w ◁ χ⁻¹_{a',b'})`
(the associator axiom of `F` three times and its naturality on whiskerings). -/
theorem Pseudofunctor.mapComp_conj_squarePaste {X X' X'' Y Y' Y'' : C} {a : X ⟶ X'} {b : X' ⟶ X''} {a' : Y ⟶ Y'}
    {b' : Y' ⟶ Y''} {w : X ⟶ Y} {w' : X' ⟶ Y'} {w'' : X'' ⟶ Y''} (σ : a ≫ w' ≅ w ≫ a') (τ : b ≫ w'' ≅ w' ≫ b') :
    (F.mapComp (a ≫ b) w'').symm ≪≫ F.map₂Iso (squarePaste σ τ) ≪≫ F.mapComp w (a' ≫ b') =
      whiskerRightIso (F.mapComp a b) (F.map w'') ≪≫
        squarePaste ((F.mapComp a w').symm ≪≫ F.map₂Iso σ ≪≫ F.mapComp w a')
          ((F.mapComp b w'').symm ≪≫ F.map₂Iso τ ≪≫ F.mapComp w' b') ≪≫
        whiskerLeftIso (F.map w) (F.mapComp a' b').symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, squarePaste_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, F.map₂_associator, Pseudofunctor.map₂_associator_inv F,
    F.map₂_whisker_left, F.map₂_whisker_right, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- A pseudofunctor carries a square conjugated by comparisons of its vertical edges to the carried square
conjugated by the carried comparisons. -/
theorem Pseudofunctor.mapComp_conj_conj {X X'' Y Y'' : C} {E : X ⟶ X''} {E₁ : X ⟶ X''} {E' : Y ⟶ Y''}
    {E₁' : Y ⟶ Y''} {w : X ⟶ Y} {w'' : X'' ⟶ Y''} (c : E ≅ E₁) (c' : E' ≅ E₁') (ξ : E₁ ≫ w'' ≅ w ≫ E₁') :
    (F.mapComp E w'').symm ≪≫ F.map₂Iso (whiskerRightIso c w'' ≪≫ ξ ≪≫ whiskerLeftIso w c'.symm) ≪≫
        F.mapComp w E' =
      whiskerRightIso (F.map₂Iso c) (F.map w'') ≪≫ ((F.mapComp E₁ w'').symm ≪≫ F.map₂Iso ξ ≪≫ F.mapComp w E₁') ≪≫
        whiskerLeftIso (F.map w) (F.map₂Iso c').symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end PseudofunctorSquares

section StrongTransSquares

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F G : C ⥤ᵖ D}
  (η : F.StrongTrans G)

/-- The pasting of the pseudonaturality cells of `η` at `p` and `q` is the cell at `p ⊙ q`, read through the
tensorators of `F` and `G` (`StrongTrans.naturality_comp`, solved for the pasting). -/
theorem StrongTrans.squarePaste_naturality {a b c : C} (p : a ⟶ b) (q : b ⟶ c) :
    squarePaste (η.naturality p) (η.naturality q) =
      whiskerRightIso (F.mapComp p q).symm (η.app c) ≪≫ η.naturality (p ≫ q) ≪≫
        whiskerLeftIso (η.app a) (G.mapComp p q) := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom]
  rw [← cancel_epi ((F.mapComp p q).hom ▷ η.app c)]
  simp only [hom_inv_whiskerRight_assoc]
  exact (η.naturality_comp p q).symm

/-- The pseudonaturality cell of `η` at `f`, through an isomorphism `θ : f ≅ g` of 1-cells
(`StrongTrans.naturality_naturality`, solved). -/
theorem StrongTrans.naturality_conj {a b : C} {f g : a ⟶ b} (θ : f ≅ g) :
    η.naturality f =
      whiskerRightIso (F.map₂Iso θ) (η.app b) ≪≫ η.naturality g ≪≫ whiskerLeftIso (η.app a) (G.map₂Iso θ).symm := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv]
  rw [← cancel_mono (η.app a ◁ G.map₂ θ.hom)]
  simp only [Category.assoc, ← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp, Iso.inv_hom_id, PrelaxFunctor.map₂_id,
    whiskerLeft_id, Category.comp_id]
  exact (η.naturality_naturality θ.hom).symm

/-- **Two events on the arguments of a pseudonatural transformation pass it in either order**: for 1-cells
`p ⊙ q ≅ q' ⊙ p'` (through `θ`, the interchange of the two events in the source), the pasting of the cells at `p`,
`q` is the pasting of the cells at `q'`, `p'`, conjugated by the images of `θ` under `F` and `G` through their
tensorators. -/
theorem StrongTrans.squarePaste_interchange {a b b' c : C} {p : a ⟶ b} {q : b ⟶ c} {q' : a ⟶ b'} {p' : b' ⟶ c}
    (θ : p ≫ q ≅ q' ≫ p') :
    squarePaste (η.naturality p) (η.naturality q) =
      whiskerRightIso ((F.mapComp p q).symm ≪≫ F.map₂Iso θ ≪≫ F.mapComp q' p') (η.app c) ≪≫
        squarePaste (η.naturality q') (η.naturality p') ≪≫
        whiskerLeftIso (η.app a) ((G.mapComp p q).symm ≪≫ G.map₂Iso θ ≪≫ G.mapComp q' p').symm := by
  rw [StrongTrans.squarePaste_naturality, StrongTrans.squarePaste_naturality, StrongTrans.naturality_conj η θ]
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv_assoc]

/-- `squarePaste_interchange` with the carried interchange moved to the left: the pasted naturality squares at `p`
then `q`, and at `q'` then `p'`, differ by the interchange `θ` carried through `F` on the left and through `G` on the
right (the form of a letter commutation in `squarePaste_hcomp_conj`). -/
theorem StrongTrans.squarePaste_comm {a b b' c : C} {p : a ⟶ b} {q : b ⟶ c} {q' : a ⟶ b'} {p' : b' ⟶ c}
    (θ : p ≫ q ≅ q' ≫ p') :
    whiskerRightIso (postNat F θ).symm (η.app c) ≪≫ squarePaste (η.naturality p) (η.naturality q) =
      squarePaste (η.naturality q') (η.naturality p') ≪≫ whiskerLeftIso (η.app a) (postNat G θ).symm := by
  rw [squarePaste_interchange η θ]
  change whiskerRightIso (postNat F θ).symm (η.app c) ≪≫ (whiskerRightIso (postNat F θ) (η.app c) ≪≫
    squarePaste (η.naturality q') (η.naturality p') ≪≫ whiskerLeftIso (η.app a) (postNat G θ).symm) = _
  ext
  simp

end StrongTransSquares

section PostNat

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A square carried through a composite pseudofunctor is the square carried through the first and then through the
second (`Pseudofunctor.comp_mapComp`). -/
theorem postNat_comp {E : Type u₃} [Bicategory.{w₃, v₃} E] (F : C ⥤ᵖ D) (G : D ⥤ᵖ E) {P Q R S : C} {a : P ⟶ Q}
    {g' : Q ⟶ R} {g : P ⟶ S} {b : S ⟶ R} (m : a ≫ g' ≅ g ≫ b) :
    postNat (F.comp G) m = postNat G (postNat F m) := by
  ext
  show (G.map₂Iso (F.mapComp a g') ≪≫ G.mapComp (F.map a) (F.map g')).inv ≫ G.map₂ (F.map₂ m.hom) ≫
      (G.map₂Iso (F.mapComp g b) ≪≫ G.mapComp (F.map g) (F.map b)).hom =
    (G.mapComp (F.map a) (F.map g')).inv ≫ G.map₂ ((F.mapComp a g').inv ≫ F.map₂ m.hom ≫ (F.mapComp g b).hom) ≫
      (G.mapComp (F.map g) (F.map b)).hom
  simp [PrelaxFunctor.map₂_comp]

/-- A pair of squares carried through a product pseudofunctor is the pair of the carried squares. -/
theorem postNat_prod {C' : Type u₃} [Bicategory.{w₃, v₃} C'] {D' : Type u₄} [Bicategory.{w₄, v₄} D']
    (F : C ⥤ᵖ D) (G : C' ⥤ᵖ D') {P Q R S : C} {a : P ⟶ Q} {g' : Q ⟶ R} {g : P ⟶ S} {b : S ⟶ R}
    {P₂ Q₂ R₂ S₂ : C'} {a₂ : P₂ ⟶ Q₂} {g₂' : Q₂ ⟶ R₂} {g₂ : P₂ ⟶ S₂} {b₂ : S₂ ⟶ R₂}
    (m : a ≫ g' ≅ g ≫ b) (m₂ : a₂ ≫ g₂' ≅ g₂ ≫ b₂) :
    postNat (F.prod G) (Iso.prod m m₂ : (a ×ₘ a₂) ≫ (g' ×ₘ g₂') ≅ (g ×ₘ g₂) ≫ (b ×ₘ b₂)) =
      Iso.prod (postNat F m) (postNat G m₂) :=
  Iso.ext (Prod.ext rfl rfl)

/-- A letter commutation carried through a pseudofunctor: if the pastings of the squares `σ`, `τ'` and `τ`, `σ'` along
`w` differ by the interchanges `I₁`, `I₂`, the pastings of the carried squares differ by the carried interchanges
(`Pseudofunctor.mapComp_conj_squarePaste`, `Pseudofunctor.mapComp_conj_conj`). -/
theorem postNat_squarePaste_comm (F : C ⥤ᵖ D) {X₁ X₁f X₁g X₁fg X₂ X₂f X₂g X₂fg : C}
    {w : X₁ ⟶ X₂} {wf : X₁f ⟶ X₂f} {wg : X₁g ⟶ X₂g} {wfg : X₁fg ⟶ X₂fg}
    {a₁ : X₁ ⟶ X₁f} {a₁' : X₁g ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg}
    {a₂ : X₂ ⟶ X₂f} {a₂' : X₂g ⟶ X₂fg} {b₂ : X₂ ⟶ X₂g} {b₂' : X₂f ⟶ X₂fg}
    {σ : a₁ ≫ wf ≅ w ≫ a₂} {σ' : a₁' ≫ wfg ≅ wg ≫ a₂'} {τ : b₁ ≫ wg ≅ w ≫ b₂} {τ' : b₁' ≫ wfg ≅ wf ≫ b₂'}
    {I₁ : a₁ ≫ b₁' ≅ b₁ ≫ a₁'} {I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂'}
    (h : whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm) :
    whiskerRightIso (postNat F I₁).symm (F.map wfg) ≪≫ squarePaste (postNat F σ) (postNat F τ') =
      squarePaste (postNat F τ) (postNat F σ') ≪≫ whiskerLeftIso (F.map w) (postNat F I₂).symm := by
  have e : squarePaste σ τ' = whiskerRightIso I₁ wfg ≪≫ squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm := by
    rw [← h]; ext; simp
  have k₁ : (F.mapComp (a₁ ≫ b₁') wfg).symm ≪≫ F.map₂Iso (squarePaste σ τ') ≪≫ F.mapComp w (a₂ ≫ b₂') =
      whiskerRightIso (F.mapComp a₁ b₁') (F.map wfg) ≪≫ squarePaste (postNat F σ) (postNat F τ') ≪≫
        whiskerLeftIso (F.map w) (F.mapComp a₂ b₂').symm :=
    Pseudofunctor.mapComp_conj_squarePaste F σ τ'
  have k₂ : (F.mapComp (b₁ ≫ a₁') wfg).symm ≪≫ F.map₂Iso (squarePaste τ σ') ≪≫ F.mapComp w (b₂ ≫ a₂') =
      whiskerRightIso (F.mapComp b₁ a₁') (F.map wfg) ≪≫ squarePaste (postNat F τ) (postNat F σ') ≪≫
        whiskerLeftIso (F.map w) (F.mapComp b₂ a₂').symm :=
    Pseudofunctor.mapComp_conj_squarePaste F τ σ'
  rw [e, Pseudofunctor.mapComp_conj_conj, k₂] at k₁
  have pinv₁ : (postNat F I₁).inv = (F.mapComp b₁ a₁').inv ≫ (F.map₂Iso I₁).inv ≫ (F.mapComp a₁ b₁').hom := by
    simp [postNat]
  have pinv₂ : (postNat F I₂).inv = (F.mapComp b₂ a₂').inv ≫ (F.map₂Iso I₂).inv ≫ (F.mapComp a₂ b₂').hom := by
    simp [postNat]
  have k := congrArg Iso.hom k₁
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] at k
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, pinv₁, pinv₂, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  rw [← cancel_mono (F.map w ◁ (F.mapComp a₂ b₂').inv)]
  simp only [Category.assoc, whiskerLeft_hom_inv, Category.comp_id]
  rw [← k]
  simp only [inv_hom_whiskerRight_assoc]

end PostNat

section UnitLetter

variable {B : Type u} [Bicategory.{w, v} B]

/-- The letter commutation of a unit letter `𝟙` under two events `t₁`, `t₂` on its strand interchanged by `θ`: the
identity transformation of the identity pseudofunctor has the naturality squares `idNat` (`StrongTrans.squarePaste_comm`
for it, `postNat_id`). -/
theorem idNat_squarePaste_comm {T Tf Tg Tfg : B} {t₁ : T ⟶ Tf} {t₂ : Tf ⟶ Tfg} {t₂' : T ⟶ Tg} {t₁' : Tg ⟶ Tfg}
    (θ : t₁ ≫ t₂ ≅ t₂' ≫ t₁') :
    whiskerRightIso θ.symm (𝟙 Tfg) ≪≫ squarePaste (idNat t₁) (idNat t₂) =
      squarePaste (idNat t₂') (idNat t₁') ≪≫ whiskerLeftIso (𝟙 T) θ.symm := by
  have h := StrongTrans.squarePaste_comm (Pseudofunctor.StrongTrans.id (Pseudofunctor.id B)) θ
  rw [postNat_id] at h
  exact h

end UnitLetter

section PostNatRebracket

variable {B : Type u} [Bicategory.{w, v} B]

/-- The strict rebracketing `(X, (Y, Z)) ↦ ((X, Y), Z)` of `B × B × B` carries a triple of squares to the rebracketed
triple (its constraints are `eqToIso rfl`). -/
theorem postNat_prodAssocInv {P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ S₂ P₃ Q₃ R₃ S₃ : B}
    {a₁ : P₁ ⟶ Q₁} {g₁' : Q₁ ⟶ R₁} {g₁ : P₁ ⟶ S₁} {b₁ : S₁ ⟶ R₁} (m₁ : a₁ ≫ g₁' ≅ g₁ ≫ b₁)
    {a₂ : P₂ ⟶ Q₂} {g₂' : Q₂ ⟶ R₂} {g₂ : P₂ ⟶ S₂} {b₂ : S₂ ⟶ R₂} (m₂ : a₂ ≫ g₂' ≅ g₂ ≫ b₂)
    {a₃ : P₃ ⟶ Q₃} {g₃' : Q₃ ⟶ R₃} {g₃ : P₃ ⟶ S₃} {b₃ : S₃ ⟶ R₃} (m₃ : a₃ ≫ g₃' ≅ g₃ ≫ b₃) :
    postNat (prodAssocInv B).toPseudofunctor
        (Iso.prod m₁ (Iso.prod m₂ m₃) :
          (a₁ ×ₘ (a₂ ×ₘ a₃)) ≫ (g₁' ×ₘ (g₂' ×ₘ g₃')) ≅ (g₁ ×ₘ (g₂ ×ₘ g₃)) ≫ (b₁ ×ₘ (b₂ ×ₘ b₃))) =
      (Iso.prod (Iso.prod m₁ m₂) m₃ :
        ((a₁ ×ₘ a₂) ×ₘ a₃) ≫ ((g₁' ×ₘ g₂') ×ₘ g₃') ≅ ((g₁ ×ₘ g₂) ×ₘ g₃) ≫ ((b₁ ×ₘ b₂) ×ₘ b₃)) := by
  ext
  show eqToHom (rfl : ((a₁ ×ₘ a₂) ×ₘ a₃) ≫ ((g₁' ×ₘ g₂') ×ₘ g₃') = ((a₁ ×ₘ a₂) ×ₘ a₃) ≫ ((g₁' ×ₘ g₂') ×ₘ g₃')) ≫
      ((m₁.hom ×ₘ m₂.hom) ×ₘ m₃.hom) ≫
      eqToHom (rfl : ((g₁ ×ₘ g₂) ×ₘ g₃) ≫ ((b₁ ×ₘ b₂) ×ₘ b₃) = ((g₁ ×ₘ g₂) ×ₘ g₃) ≫ ((b₁ ×ₘ b₂) ×ₘ b₃)) =
    (m₁.hom ×ₘ m₂.hom) ×ₘ m₃.hom
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

end PostNatRebracket

section PostNatAssoc

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- A triple of squares carried through the source `(X ⊗ Y) ⊗ Z` of the associator: the first two through `⊗`, then
the pair with the third through `⊗` (`postNat_comp`, `postNat_prod`, `postNat_id`, `postNat_prodAssocInv`). -/
theorem postNat_assocSource {P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ S₂ P₃ Q₃ R₃ S₃ : B}
    {a₁ : P₁ ⟶ Q₁} {g₁' : Q₁ ⟶ R₁} {g₁ : P₁ ⟶ S₁} {b₁ : S₁ ⟶ R₁} (m₁ : a₁ ≫ g₁' ≅ g₁ ≫ b₁)
    {a₂ : P₂ ⟶ Q₂} {g₂' : Q₂ ⟶ R₂} {g₂ : P₂ ⟶ S₂} {b₂ : S₂ ⟶ R₂} (m₂ : a₂ ≫ g₂' ≅ g₂ ≫ b₂)
    {a₃ : P₃ ⟶ Q₃} {g₃' : Q₃ ⟶ R₃} {g₃ : P₃ ⟶ S₃} {b₃ : S₃ ⟶ R₃} (m₃ : a₃ ≫ g₃' ≅ g₃ ≫ b₃) :
    postNat (assocSource B (tensorFun B))
        (Iso.prod m₁ (Iso.prod m₂ m₃) :
          (a₁ ×ₘ (a₂ ×ₘ a₃)) ≫ (g₁' ×ₘ (g₂' ×ₘ g₃')) ≅ (g₁ ×ₘ (g₂ ×ₘ g₃)) ≫ (b₁ ×ₘ (b₂ ×ₘ b₃))) =
      postNat (tensorFun B)
        (Iso.prod (postNat (tensorFun B) (Iso.prod m₁ m₂ : (a₁ ×ₘ a₂) ≫ (g₁' ×ₘ g₂') ≅ (g₁ ×ₘ g₂) ≫ (b₁ ×ₘ b₂))) m₃ :
          ((a₁ ⊗ₘ a₂) ×ₘ a₃) ≫ ((g₁' ⊗ₘ g₂') ×ₘ g₃') ≅ ((g₁ ⊗ₘ g₂) ×ₘ g₃) ≫ ((b₁ ⊗ₘ b₂) ×ₘ b₃)) := by
  show postNat ((prodAssocInv B).toPseudofunctor.comp (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)))
    _ = _
  rw [postNat_comp, postNat_comp, postNat_prodAssocInv]
  change postNat (tensorFun B) (postNat ((tensorFun B).prod (Pseudofunctor.id B))
    (Iso.prod (Iso.prod m₁ m₂) m₃ :
      ((a₁ ×ₘ a₂) ×ₘ a₃) ≫ ((g₁' ×ₘ g₂') ×ₘ g₃') ≅ ((g₁ ×ₘ g₂) ×ₘ g₃) ≫ ((b₁ ×ₘ b₂) ×ₘ b₃))) = _
  rw [postNat_prod, postNat_id]
  rfl

/-- A triple of squares carried through the target `X ⊗ (Y ⊗ Z)` of the associator: the last two through `⊗`, then
the first with the pair through `⊗`. -/
theorem postNat_assocTarget {P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ S₂ P₃ Q₃ R₃ S₃ : B}
    {a₁ : P₁ ⟶ Q₁} {g₁' : Q₁ ⟶ R₁} {g₁ : P₁ ⟶ S₁} {b₁ : S₁ ⟶ R₁} (m₁ : a₁ ≫ g₁' ≅ g₁ ≫ b₁)
    {a₂ : P₂ ⟶ Q₂} {g₂' : Q₂ ⟶ R₂} {g₂ : P₂ ⟶ S₂} {b₂ : S₂ ⟶ R₂} (m₂ : a₂ ≫ g₂' ≅ g₂ ≫ b₂)
    {a₃ : P₃ ⟶ Q₃} {g₃' : Q₃ ⟶ R₃} {g₃ : P₃ ⟶ S₃} {b₃ : S₃ ⟶ R₃} (m₃ : a₃ ≫ g₃' ≅ g₃ ≫ b₃) :
    postNat (assocTarget B (tensorFun B))
        (Iso.prod m₁ (Iso.prod m₂ m₃) :
          (a₁ ×ₘ (a₂ ×ₘ a₃)) ≫ (g₁' ×ₘ (g₂' ×ₘ g₃')) ≅ (g₁ ×ₘ (g₂ ×ₘ g₃)) ≫ (b₁ ×ₘ (b₂ ×ₘ b₃))) =
      postNat (tensorFun B)
        (Iso.prod m₁ (postNat (tensorFun B) (Iso.prod m₂ m₃ : (a₂ ×ₘ a₃) ≫ (g₂' ×ₘ g₃') ≅ (g₂ ×ₘ g₃) ≫ (b₂ ×ₘ b₃))) :
          (a₁ ×ₘ (a₂ ⊗ₘ a₃)) ≫ (g₁' ×ₘ (g₂' ⊗ₘ g₃')) ≅ (g₁ ×ₘ (g₂ ⊗ₘ g₃)) ≫ (b₁ ×ₘ (b₂ ⊗ₘ b₃))) := by
  show postNat (((Pseudofunctor.id B).prod (tensorFun B)).comp (tensorFun B)) _ = _
  rw [postNat_comp, postNat_prod, postNat_id]
  rfl

variable {Z Zf Zg Zfg W Wf Wg Wfg T Tf Tg Tfg : B} {z₁ : Z ⟶ Zf} {z₂ : Zf ⟶ Zfg} {z₂' : Z ⟶ Zg} {z₁' : Zg ⟶ Zfg}
  {w₁ : W ⟶ Wf} {w₂ : Wf ⟶ Wfg} {w₂' : W ⟶ Wg} {w₁' : Wg ⟶ Wfg} {t₁ : T ⟶ Tf} {t₂ : Tf ⟶ Tfg} {t₂' : T ⟶ Tg}
  {t₁' : Tg ⟶ Tfg}

/-- Two events spread over three strands, `(z₁, w₁, t₁)` then `(z₂, w₂, t₂)`, interchanged strand by strand by `θz`,
`θw`, `θt` into `(z₂', w₂', t₂')` then `(z₁', w₁', t₁')`, on the right-nested product `Z ⊗ (W ⊗ T)`: the strand
interchanges carried through `⊗` twice (`postNat_assocTarget`). -/
def nestedInterchangeR (θz : z₁ ≫ z₂ ≅ z₂' ≫ z₁') (θw : w₁ ≫ w₂ ≅ w₂' ≫ w₁') (θt : t₁ ≫ t₂ ≅ t₂' ≫ t₁') :
    (z₁ ⊗ₘ (w₁ ⊗ₘ t₁)) ≫ (z₂ ⊗ₘ (w₂ ⊗ₘ t₂)) ≅ (z₂' ⊗ₘ (w₂' ⊗ₘ t₂')) ≫ (z₁' ⊗ₘ (w₁' ⊗ₘ t₁')) :=
  postNat (tensorFun B)
    (Iso.prod θz (postNat (tensorFun B) (Iso.prod θw θt : (w₁ ×ₘ t₁) ≫ (w₂ ×ₘ t₂) ≅ (w₂' ×ₘ t₂') ≫ (w₁' ×ₘ t₁'))) :
      (z₁ ×ₘ (w₁ ⊗ₘ t₁)) ≫ (z₂ ×ₘ (w₂ ⊗ₘ t₂)) ≅ (z₂' ×ₘ (w₂' ⊗ₘ t₂')) ≫ (z₁' ×ₘ (w₁' ⊗ₘ t₁')))

/-- The same two events on the left-nested product `(Z ⊗ W) ⊗ T` (`postNat_assocSource`). -/
def nestedInterchangeL (θz : z₁ ≫ z₂ ≅ z₂' ≫ z₁') (θw : w₁ ≫ w₂ ≅ w₂' ≫ w₁') (θt : t₁ ≫ t₂ ≅ t₂' ≫ t₁') :
    ((z₁ ⊗ₘ w₁) ⊗ₘ t₁) ≫ ((z₂ ⊗ₘ w₂) ⊗ₘ t₂) ≅ ((z₂' ⊗ₘ w₂') ⊗ₘ t₂') ≫ ((z₁' ⊗ₘ w₁') ⊗ₘ t₁') :=
  postNat (tensorFun B)
    (Iso.prod (postNat (tensorFun B) (Iso.prod θz θw : (z₁ ×ₘ w₁) ≫ (z₂ ×ₘ w₂) ≅ (z₂' ×ₘ w₂') ≫ (z₁' ×ₘ w₁'))) θt :
      ((z₁ ⊗ₘ w₁) ×ₘ t₁) ≫ ((z₂ ⊗ₘ w₂) ×ₘ t₂) ≅ ((z₂' ⊗ₘ w₂') ×ₘ t₂') ≫ ((z₁' ⊗ₘ w₁') ×ₘ t₁'))

end PostNatAssoc

section PostNatBricks

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `U_W ⊗ −` on a rewriting of two factors is the square `(l ; r⁻¹ at U_W, h)` carried through `⊗`. -/
theorem tlComp₂₂_eq_postNat (W : B) {Y Z Z' V : B} {a : Y ⟶ Z} {b : Z ⟶ V} {a' : Y ⟶ Z'} {b' : Z' ⟶ V}
    (h : a ≫ b ≅ a' ≫ b') :
    tlComp₂₂ W h = postNat (tensorFun B) (Iso.prod (λ_ (𝟙 W) ≪≫ (ρ_ (𝟙 W)).symm) h) := by
  ext
  simp only [tlComp₂₂, tensorLeftComp, tlWhisk, postNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp [unitors_inv_equal]) (by simp)

/-- `blockInterchange g f` is the pair of unit swaps `(l_g ; r_g⁻¹, r_f ; l_f⁻¹)` carried through `⊗`. -/
theorem blockInterchange_eq_postNat {X X' Y Y' : B} (g : X ⟶ X') (f : Y ⟶ Y') :
    blockInterchange g f =
      postNat (tensorFun B) (Iso.prod (λ_ g ≪≫ (ρ_ g).symm) (ρ_ f ≪≫ (λ_ f).symm)) := by
  ext
  simp only [blockInterchange, unitBlockMerge, blockUnitMerge, postNat, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Category.assoc]
  rw [← PrelaxFunctor.map₂_comp_assoc]
  congr 2

end PostNatBricks

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section WordTransport

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The pseudonaturality cell of the braiding at two identity boxes `e ≅ U_X`, `f ≅ U_Y` is the unit swap of the box
`e ⊗ f` past `b_{X,Y}` into `f ⊗ e`, through `⊗(ι, κ) ; ι_{X,Y}` and `⊗(κ, ι) ; ι_{Y,X}` (`braidNat_natural` at `(ι, κ)`
and the unit axiom `braidNat_id_id_hom`). -/
theorem braidNat_box {X Y : B} {e : X ⟶ X} {f : Y ⟶ Y} (ι : e ≅ 𝟙 X) (κ : f ≅ 𝟙 Y) :
    braidNat e f =
      unitSwapIso ((tensorFun B).map₂Iso (Iso.prod ι κ) ≪≫ (tensorFun B).mapId (X, Y))
        ((tensorFun B).map₂Iso (Iso.prod κ ι) ≪≫ (tensorFun B).mapId (Y, X)) (braid X Y) := by
  refine unitSwapIso_of_natural _ _ _ _ _ _ ?_
  rw [unitSwapIso_hom, ← braidNat_id_id_hom]
  exact braidNat_natural ι.hom κ.hom

/-- The unit constraint of a stacking at the identity: `s.hom (U_X) ≅ U_{(s.fill X).eval}`, by recursion on the
stacking (`Iso.refl` at an atom, `⊗` of the two constraints followed by `ι` at a tensor); it is the nested unit
constraint of the identity box the generated removal isos carry. -/
def Obj.homIdIso (X : B) : ∀ s : Obj (Option B), s.hom (𝟙 X) ≅ 𝟙 (s.fill X).eval
  | .atom none => Iso.refl _
  | .atom (some _) => Iso.refl _
  | .tensor s t =>
      (tensorFun B).map₂Iso (Iso.prod (Obj.homIdIso X s) (Obj.homIdIso X t)) ≪≫
        (tensorFun B).mapId ((s.fill X).eval, (t.fill X).eval)

/-- **The transport of a coherence word along the identity is the unit swap of the stacking's identity box**:
`Word.transport (U_X) w = unitSwapIso (homIdIso s) (homIdIso t) w(X)`, by induction on the word: the unit axioms
of `a`, `a•`, `b` at the cells (`assocNat_id_id_id`, `assocInvNat_id_id_id`, `braidNat_id_id_hom`, through the
naturality of the cells in the 2-cells `homIdIso`), `unitSwapIso_comp` for a composite, and the tensorator's
unit axioms (`Pseudofunctor.mapComp_conj_unitSwapIso`, `unitSwapIso_prod`) for a whiskering. The box moves of a
slot program across a crossing (`Word.transport Z w` at `Z = U_A`) read it. -/
theorem Word.transport_id (X : B) : ∀ {s t : Obj (Option B)} (w : Word s t),
    Word.transport (𝟙 X) w = unitSwapIso (Obj.homIdIso X s) (Obj.homIdIso X t) (w.fill X).eval
  | _, _, .id s => by
      rw [Word.transport]
      exact (unitSwapIso_id (Obj.homIdIso X s)).symm
  | _, _, .assoc s t r => by
      rw [Word.transport]
      exact assocNat_box (Obj.homIdIso X s) (Obj.homIdIso X t) (Obj.homIdIso X r)
  | _, _, .assocInv s t r => by
      rw [Word.transport]
      exact assocInvNat_box (Obj.homIdIso X s) (Obj.homIdIso X t) (Obj.homIdIso X r)
  | _, _, .braid s t => by
      rw [Word.transport]
      exact braidNat_box (Obj.homIdIso X s) (Obj.homIdIso X t)
  | _, _, .comp g h => by
      rw [Word.transport, Word.transport_id X g, Word.transport_id X h]
      erw [unitSwapIso_comp]
      rfl
  | _, _, .whiskerL p g => by
      rw [Word.transport, Word.transport_id X g, ← unitSwapIso_id (Obj.homIdIso X p), unitSwapIso_prod]
      erw [Pseudofunctor.mapComp_conj_unitSwapIso]
      rfl
  | _, _, .whiskerR g q => by
      rw [Word.transport, Word.transport_id X g, ← unitSwapIso_id (Obj.homIdIso X q), unitSwapIso_prod]
      erw [Pseudofunctor.mapComp_conj_unitSwapIso]
      rfl

/-- The composition constraint of a stacking at a composite 1-cell on the hole: `s.hom (f ⊙ g) ≅ s.hom f ⊙ s.hom g`,
by recursion on the stacking (`Iso.refl` at the hole, `l°⁻¹` at an atom, `⊗` of the two constraints followed by the
tensorator `χ` at a tensor). -/
def Obj.homComp {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    ∀ s : Obj (Option B), s.hom (f ≫ g) ≅ s.hom f ≫ s.hom g
  | .atom none => Iso.refl _
  | .atom (some Y) => (λ_ (𝟙 Y)).symm
  | .tensor s t =>
      (tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g s) (Obj.homComp f g t)) ≪≫
        (tensorFun B).mapComp (s.hom f ×ₘ t.hom f) (s.hom g ×ₘ t.hom g)

end WordTransport

section WordTransportBraidComp

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- `b_{(f ⊙ g, h ⊙ k)}` is the pasting of `b_{(f, h)}`, `b_{(g, k)}` through the tensorators `χ_{(f,h),(g,k)}`,
`χ_{(h,f),(k,g)}` (`StrongTrans.naturality_comp` of `b`; the tensorator of `braidTarget` is that of `⊗` after the strict
`swap`). -/
theorem braidNat_comp {X X' X'' Y Y' Y'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (h : Y ⟶ Y') (k : Y' ⟶ Y'') :
    braidNat (f ≫ g) (h ≫ k) =
      whiskerRightIso ((tensorFun B).mapComp (f ×ₘ h) (g ×ₘ k)) (braid X'' Y'') ≪≫
        squarePaste (braidNat f h) (braidNat g k) ≪≫
        whiskerLeftIso (braid X Y) ((tensorFun B).mapComp (h ×ₘ f) (k ×ₘ g)).symm := by
  have hc := (braidEquiv B).hom.naturality_comp (f ×ₘ h) (g ×ₘ k)
  simp only [Pseudofunctor.comp_mapComp] at hc
  have e : (tensorFun B).map₂Iso ((Bicategory.Prod.swap B B).toPseudofunctor.mapComp (f ×ₘ h) (g ×ₘ k)) =
      Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (eqToHom rfl) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id]; rfl
  rw [e] at hc
  erw [Iso.trans_hom, Iso.refl_hom, Category.id_comp] at hc
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom]
  rw [← cancel_mono (braid X Y ◁ ((tensorFun B).mapComp (h ×ₘ f) (k ×ₘ g)).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact hc

end WordTransportBraidComp

section WordTransportMono

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `a_{(f ⊙ f', g ⊙ g', h ⊙ h')}` is the pasting of `a_{(f,g,h)}`, `a_{(f',g',h')}` through the tensorators of
`⊗ ∘ (⊗ × 1)` and `⊗ ∘ (1 × ⊗)` (`StrongTrans.naturality_comp` of `a`; `prodAssocInv` is strict). -/
theorem assocNat_comp {X X' X'' Y Y' Y'' Z Z' Z'' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
    (h : Z ⟶ Z') (h' : Z' ⟶ Z'') :
    assocNat (f ≫ f') (g ≫ g') (h ≫ h') =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (f ×ₘ g) (f' ×ₘ g')) (Iso.refl (h ≫ h'))) ≪≫
          (tensorFun B).mapComp ((f ⊗ₘ g) ×ₘ h) ((f' ⊗ₘ g') ×ₘ h')) (assoc X'' Y'' Z'') ≪≫
        squarePaste (assocNat f g h) (assocNat f' g' h') ≪≫
        whiskerLeftIso (assoc X Y Z) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ≫ f'))
          ((tensorFun B).mapComp (g ×ₘ h) (g' ×ₘ h'))) ≪≫
          (tensorFun B).mapComp (f ×ₘ (g ⊗ₘ h)) (f' ×ₘ (g' ⊗ₘ h'))).symm := by
  have hc := (assocEquiv B).hom.naturality_comp (f ×ₘ (g ×ₘ h)) (f' ×ₘ (g' ×ₘ h'))
  simp only [Pseudofunctor.comp_mapComp] at hc
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (f ×ₘ (g ×ₘ h)) (f' ×ₘ (g' ×ₘ h'))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at hc
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at hc
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom]
  rw [← cancel_mono (assoc X Y Z ◁ ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ≫ f'))
    ((tensorFun B).mapComp (g ×ₘ h) (g' ×ₘ h'))) ≪≫ (tensorFun B).mapComp (f ×ₘ (g ⊗ₘ h)) (f' ×ₘ (g' ⊗ₘ h'))).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact hc

/-- `a•_{(f ⊙ f', g ⊙ g', h ⊙ h')}` is the pasting of `a•_{(f,g,h)}`, `a•_{(f',g',h')}` through the tensorators
(`StrongTrans.naturality_comp` of `a•`). -/
theorem assocInvNat_comp {X X' X'' Y Y' Y'' Z Z' Z'' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
    (h : Z ⟶ Z') (h' : Z' ⟶ Z'') :
    assocInvNat (f ≫ f') (g ≫ g') (h ≫ h') =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (f ≫ f'))
          ((tensorFun B).mapComp (g ×ₘ h) (g' ×ₘ h'))) ≪≫
          (tensorFun B).mapComp (f ×ₘ (g ⊗ₘ h)) (f' ×ₘ (g' ⊗ₘ h'))) (assocInv X'' Y'' Z'') ≪≫
        squarePaste (assocInvNat f g h) (assocInvNat f' g' h') ≪≫
        whiskerLeftIso (assocInv X Y Z) ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (f ×ₘ g) (f' ×ₘ g'))
          (Iso.refl (h ≫ h'))) ≪≫ (tensorFun B).mapComp ((f ⊗ₘ g) ×ₘ h) ((f' ⊗ₘ g') ×ₘ h')).symm := by
  have hc := (assocEquiv B).inv.naturality_comp (f ×ₘ (g ×ₘ h)) (f' ×ₘ (g' ×ₘ h'))
  simp only [Pseudofunctor.comp_mapComp] at hc
  have e : (((tensorFun B).prod (Pseudofunctor.id B)).comp (tensorFun B)).map₂Iso
      ((prodAssocInv B).mapComp (f ×ₘ (g ×ₘ h)) (f' ×ₘ (g' ×ₘ h'))) = Iso.refl _ := by
    ext
    show (tensorFun B).map₂ (((tensorFun B).prod (Pseudofunctor.id B)).map₂ (eqToHom rfl)) = _
    rw [eqToHom_refl, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]; rfl
  rw [e] at hc
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.refl_hom, Category.id_comp] at hc
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, squarePaste_hom]
  rw [← cancel_mono (assocInv X Y Z ◁ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).mapComp (f ×ₘ g) (f' ×ₘ g'))
    (Iso.refl (h ≫ h'))) ≪≫ (tensorFun B).mapComp ((f ⊗ₘ g) ×ₘ h) ((f' ⊗ₘ g') ×ₘ h')).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact hc

end WordTransportMono

section WordTransport

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The `braid` case of `Word.transport_comp`, in the vocabulary of the strands: `braidNat_natural` at the constraints
`homComp s`, `homComp t` and `braidNat_comp`. -/
theorem transport_comp_braid {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (s t : Obj (Option B)) :
    braidNat (Obj.hom (f ≫ g) s) (Obj.hom (f ≫ g) t) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g s) (Obj.homComp f g t)) ≪≫
          (tensorFun B).mapComp (Obj.hom f s ×ₘ Obj.hom f t) (Obj.hom g s ×ₘ Obj.hom g t))
          (braid (Obj.fill X'' s).eval (Obj.fill X'' t).eval) ≪≫
        squarePaste (braidNat (Obj.hom f s) (Obj.hom f t)) (braidNat (Obj.hom g s) (Obj.hom g t)) ≪≫
        whiskerLeftIso (braid (Obj.fill X s).eval (Obj.fill X t).eval)
          ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g t) (Obj.homComp f g s)) ≪≫
            (tensorFun B).mapComp (Obj.hom f t ×ₘ Obj.hom f s) (Obj.hom g t ×ₘ Obj.hom g s)).symm := by
  have hn := braidNat_natural (Obj.homComp f g s).hom (Obj.homComp f g t).hom
  rw [braidNat_comp] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hn
  rw [← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom] at hn
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← cancel_mono (braid _ _ ◁ ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g t) (Obj.homComp f g s))).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  exact hn.symm

end WordTransport

section WordTransportMono

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

/-- `⊗` on a pair of isomorphisms whose first component is a composite: the second component is split off as an
identity (`(α ; β, γ) = (α, γ) ; (β, 𝟙)`). -/
theorem map₂Iso_prod_trans_left {X X' Y Y' : B} {f f' f'' : X ⟶ X'} {g g' : Y ⟶ Y'} (α : f ≅ f') (β : f' ≅ f'')
    (γ : g ≅ g') :
    (tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (Iso.prod (α ≪≫ β) γ) =
      (tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (Iso.prod α γ) ≪≫
        (tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (Iso.prod β (Iso.refl g')) := by
  ext
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.trans_hom, Iso.prod_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- The mirror of `map₂Iso_prod_trans_left`: `(α, β ; γ) = (α, β) ; (𝟙, γ)`. -/
theorem map₂Iso_prod_trans_right {X X' Y Y' : B} {f f' : X ⟶ X'} {g g' g'' : Y ⟶ Y'} (α : f ≅ f') (β : g ≅ g')
    (γ : g' ≅ g'') :
    (tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (Iso.prod α (β ≪≫ γ)) =
      (tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (Iso.prod α β) ≪≫
        (tensorFun B).map₂Iso (a := (X, Y)) (b := (X', Y')) (Iso.prod (Iso.refl f') γ) := by
  ext
  simp only [PrelaxFunctor.map₂Iso_hom, Iso.trans_hom, Iso.prod_hom, Iso.refl_hom, ← PrelaxFunctor.map₂_comp]
  congr 1
  exact Prod.ext (by simp) (by simp)

end WordTransportMono

section WordTransport

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The `assoc` case of `Word.transport_comp`, in the vocabulary of the strands: `assocNat_natural` at the
constraints `homComp s`, `homComp t`, `homComp r` and `assocNat_comp`. -/
theorem transport_comp_assoc {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (s t r : Obj (Option B)) :
    assocNat (Obj.hom (f ≫ g) s) (Obj.hom (f ≫ g) t) (Obj.hom (f ≫ g) r) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g s)
            (Obj.homComp f g t)) ≪≫ (tensorFun B).mapComp (Obj.hom f s ×ₘ Obj.hom f t) (Obj.hom g s ×ₘ Obj.hom g t))
            (Obj.homComp f g r)) ≪≫
          (tensorFun B).mapComp ((Obj.hom f s ⊗ₘ Obj.hom f t) ×ₘ Obj.hom f r) ((Obj.hom g s ⊗ₘ Obj.hom g t) ×ₘ Obj.hom g r))
          (assoc (Obj.fill X'' s).eval (Obj.fill X'' t).eval (Obj.fill X'' r).eval) ≪≫
        squarePaste (assocNat (Obj.hom f s) (Obj.hom f t) (Obj.hom f r)) (assocNat (Obj.hom g s) (Obj.hom g t) (Obj.hom g r)) ≪≫
        whiskerLeftIso (assoc (Obj.fill X s).eval (Obj.fill X t).eval (Obj.fill X r).eval)
          ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g s) ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g t)
            (Obj.homComp f g r)) ≪≫ (tensorFun B).mapComp (Obj.hom f t ×ₘ Obj.hom f r) (Obj.hom g t ×ₘ Obj.hom g r))) ≪≫
          (tensorFun B).mapComp (Obj.hom f s ×ₘ (Obj.hom f t ⊗ₘ Obj.hom f r)) (Obj.hom g s ×ₘ (Obj.hom g t ⊗ₘ Obj.hom g r))).symm := by
  have hn := assocNat_natural (Obj.homComp f g s).hom (Obj.homComp f g t).hom (Obj.homComp f g r).hom
  rw [assocNat_comp] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hn
  rw [← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom,
    ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom] at hn
  rw [map₂Iso_prod_trans_left, map₂Iso_prod_trans_right]
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← cancel_mono (assoc _ _ _ ◁ ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g s)
    ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g t) (Obj.homComp f g r))))).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  simp only [Iso.trans_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc] at hn
  exact hn.symm

/-- The `assocInv` case of `Word.transport_comp`, in the vocabulary of the strands: `assocInvNat_natural` at the
constraints and `assocInvNat_comp`. -/
theorem transport_comp_assocInv {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (s t r : Obj (Option B)) :
    assocInvNat (Obj.hom (f ≫ g) s) (Obj.hom (f ≫ g) t) (Obj.hom (f ≫ g) r) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g s) ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g t)
            (Obj.homComp f g r)) ≪≫ (tensorFun B).mapComp (Obj.hom f t ×ₘ Obj.hom f r) (Obj.hom g t ×ₘ Obj.hom g r))) ≪≫
          (tensorFun B).mapComp (Obj.hom f s ×ₘ (Obj.hom f t ⊗ₘ Obj.hom f r)) (Obj.hom g s ×ₘ (Obj.hom g t ⊗ₘ Obj.hom g r)))
          (assocInv (Obj.fill X'' s).eval (Obj.fill X'' t).eval (Obj.fill X'' r).eval) ≪≫
        squarePaste (assocInvNat (Obj.hom f s) (Obj.hom f t) (Obj.hom f r))
          (assocInvNat (Obj.hom g s) (Obj.hom g t) (Obj.hom g r)) ≪≫
        whiskerLeftIso (assocInv (Obj.fill X s).eval (Obj.fill X t).eval (Obj.fill X r).eval)
          ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g s)
            (Obj.homComp f g t)) ≪≫ (tensorFun B).mapComp (Obj.hom f s ×ₘ Obj.hom f t) (Obj.hom g s ×ₘ Obj.hom g t))
            (Obj.homComp f g r)) ≪≫
          (tensorFun B).mapComp ((Obj.hom f s ⊗ₘ Obj.hom f t) ×ₘ Obj.hom f r) ((Obj.hom g s ⊗ₘ Obj.hom g t) ×ₘ Obj.hom g r)).symm := by
  have hn := assocInvNat_natural (Obj.homComp f g s).hom (Obj.homComp f g t).hom (Obj.homComp f g r).hom
  rw [assocInvNat_comp] at hn
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at hn
  rw [← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom,
    ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom] at hn
  rw [map₂Iso_prod_trans_left, map₂Iso_prod_trans_right]
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc]
  rw [← cancel_mono (assocInv _ _ _ ◁ ((tensorFun B).map₂Iso (Iso.prod ((tensorFun B).map₂Iso (Iso.prod
    (Obj.homComp f g s) (Obj.homComp f g t))) (Obj.homComp f g r))).hom)]
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  simp only [Iso.trans_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc] at hn
  exact hn.symm

/-- The `whiskerL` case of `Word.transport_comp`, in the vocabulary of the strands (the induction hypothesis `ih` for
`u`): the first component is the `id` case (`squarePaste_unit`), the pair of conjugated squares is a conjugated pair
(`prod_conj`, `squarePaste_prod`), and `⊗` carries it to the conjugated pasting (`Pseudofunctor.mapComp_conj_conj`,
`Pseudofunctor.mapComp_conj_squarePaste`). -/
theorem transport_comp_whiskerL {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') (p : Obj (Option B)) {s t : Obj (Option B)}
    (u : Word s t)
    (ih : Word.transport (f ≫ g) u = whiskerRightIso (Obj.homComp f g s) (u.fill X'').eval ≪≫
      squarePaste (Word.transport f u) (Word.transport g u) ≪≫ whiskerLeftIso (u.fill X).eval (Obj.homComp f g t).symm) :
    ((tensorFun B).mapComp (Obj.hom (f ≫ g) p ×ₘ Obj.hom (f ≫ g) s) (𝟙 (p.fill X'').eval ×ₘ (u.fill X'').eval)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (ρ_ (Obj.hom (f ≫ g) p) ≪≫ (λ_ (Obj.hom (f ≫ g) p)).symm)
          (Word.transport (f ≫ g) u)) ≪≫
        (tensorFun B).mapComp (𝟙 (p.fill X).eval ×ₘ (u.fill X).eval) (Obj.hom (f ≫ g) p ×ₘ Obj.hom (f ≫ g) t) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g p) (Obj.homComp f g s)) ≪≫
          (tensorFun B).mapComp (Obj.hom f p ×ₘ Obj.hom f s) (Obj.hom g p ×ₘ Obj.hom g s))
          (𝟙 (p.fill X'').eval ⊗ₘ (u.fill X'').eval) ≪≫
        squarePaste
          (((tensorFun B).mapComp (Obj.hom f p ×ₘ Obj.hom f s) (𝟙 (p.fill X').eval ×ₘ (u.fill X').eval)).symm ≪≫
            (tensorFun B).map₂Iso (Iso.prod (ρ_ (Obj.hom f p) ≪≫ (λ_ (Obj.hom f p)).symm) (Word.transport f u)) ≪≫
            (tensorFun B).mapComp (𝟙 (p.fill X).eval ×ₘ (u.fill X).eval) (Obj.hom f p ×ₘ Obj.hom f t))
          (((tensorFun B).mapComp (Obj.hom g p ×ₘ Obj.hom g s) (𝟙 (p.fill X'').eval ×ₘ (u.fill X'').eval)).symm ≪≫
            (tensorFun B).map₂Iso (Iso.prod (ρ_ (Obj.hom g p) ≪≫ (λ_ (Obj.hom g p)).symm) (Word.transport g u)) ≪≫
            (tensorFun B).mapComp (𝟙 (p.fill X').eval ×ₘ (u.fill X').eval) (Obj.hom g p ×ₘ Obj.hom g t)) ≪≫
        whiskerLeftIso (𝟙 (p.fill X).eval ⊗ₘ (u.fill X).eval)
          ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g p) (Obj.homComp f g t)) ≪≫
            (tensorFun B).mapComp (Obj.hom f p ×ₘ Obj.hom f t) (Obj.hom g p ×ₘ Obj.hom g t)).symm := by
  rw [ih, ← squarePaste_unit (Obj.homComp f g p), prod_conj, squarePaste_prod]
  erw [Pseudofunctor.mapComp_conj_conj, Pseudofunctor.mapComp_conj_squarePaste]
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, whiskerLeft_comp, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Category.assoc]

/-- The `whiskerR` case of `Word.transport_comp`, in the vocabulary of the strands (mirror of
`transport_comp_whiskerL`). -/
theorem transport_comp_whiskerR {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') {s t : Obj (Option B)} (u : Word s t)
    (q : Obj (Option B))
    (ih : Word.transport (f ≫ g) u = whiskerRightIso (Obj.homComp f g s) (u.fill X'').eval ≪≫
      squarePaste (Word.transport f u) (Word.transport g u) ≪≫ whiskerLeftIso (u.fill X).eval (Obj.homComp f g t).symm) :
    ((tensorFun B).mapComp (Obj.hom (f ≫ g) s ×ₘ Obj.hom (f ≫ g) q) ((u.fill X'').eval ×ₘ 𝟙 (q.fill X'').eval)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Word.transport (f ≫ g) u)
          (ρ_ (Obj.hom (f ≫ g) q) ≪≫ (λ_ (Obj.hom (f ≫ g) q)).symm)) ≪≫
        (tensorFun B).mapComp ((u.fill X).eval ×ₘ 𝟙 (q.fill X).eval) (Obj.hom (f ≫ g) t ×ₘ Obj.hom (f ≫ g) q) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g s) (Obj.homComp f g q)) ≪≫
          (tensorFun B).mapComp (Obj.hom f s ×ₘ Obj.hom f q) (Obj.hom g s ×ₘ Obj.hom g q))
          ((u.fill X'').eval ⊗ₘ 𝟙 (q.fill X'').eval) ≪≫
        squarePaste
          (((tensorFun B).mapComp (Obj.hom f s ×ₘ Obj.hom f q) ((u.fill X').eval ×ₘ 𝟙 (q.fill X').eval)).symm ≪≫
            (tensorFun B).map₂Iso (Iso.prod (Word.transport f u) (ρ_ (Obj.hom f q) ≪≫ (λ_ (Obj.hom f q)).symm)) ≪≫
            (tensorFun B).mapComp ((u.fill X).eval ×ₘ 𝟙 (q.fill X).eval) (Obj.hom f t ×ₘ Obj.hom f q))
          (((tensorFun B).mapComp (Obj.hom g s ×ₘ Obj.hom g q) ((u.fill X'').eval ×ₘ 𝟙 (q.fill X'').eval)).symm ≪≫
            (tensorFun B).map₂Iso (Iso.prod (Word.transport g u) (ρ_ (Obj.hom g q) ≪≫ (λ_ (Obj.hom g q)).symm)) ≪≫
            (tensorFun B).mapComp ((u.fill X').eval ×ₘ 𝟙 (q.fill X').eval) (Obj.hom g t ×ₘ Obj.hom g q)) ≪≫
        whiskerLeftIso ((u.fill X).eval ⊗ₘ 𝟙 (q.fill X).eval)
          ((tensorFun B).map₂Iso (Iso.prod (Obj.homComp f g t) (Obj.homComp f g q)) ≪≫
            (tensorFun B).mapComp (Obj.hom f t ×ₘ Obj.hom f q) (Obj.hom g t ×ₘ Obj.hom g q)).symm := by
  rw [ih, ← squarePaste_unit (Obj.homComp f g q), prod_conj, squarePaste_prod]
  erw [Pseudofunctor.mapComp_conj_conj, Pseudofunctor.mapComp_conj_squarePaste]
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, whiskerLeft_comp, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
    Iso.prod_inv, Category.assoc]

/-- (U3) **The transport of a coherence word along a composite is the pasting of the two transports**:
`Word.transport (f ⊙ g) w = (homComp s ▷ w(X'')) ; squarePaste (transport f w) (transport g w) ; (w(X) ◁ homComp t⁻¹)`,
by induction on the word: `StrongTrans.naturality_comp` of `a`, `a•`, `b` at the cells (through
`naturality_naturality` in the 2-cells `homComp`), the associators for a composite, the tensorator's composition
axiom for a whiskering. The slot bricks `Word.transport Z₁ w` at the opened `Z₁ = (U ⊗ E*_8) ⊙ C*_7` read it: the
transport of the pair-bundle across a crossing is the transport of `E*_8` then of `C*_7`. -/
theorem Word.transport_comp {X X' X'' : B} (f : X ⟶ X') (g : X' ⟶ X'') :
    ∀ {s t : Obj (Option B)} (w : Word s t),
      Word.transport (f ≫ g) w =
        whiskerRightIso (Obj.homComp f g s) (w.fill X'').eval ≪≫
          squarePaste (Word.transport f w) (Word.transport g w) ≪≫
          whiskerLeftIso (w.fill X).eval (Obj.homComp f g t).symm
  | _, _, .id s => by
      ext
      simp only [Word.transport, Word.fill, Word.eval, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        Iso.symm_hom, squarePaste_hom]
      rw [show ∀ {P Q R : B} (a : P ⟶ Q) (b : Q ⟶ R),
          (α_ a b (𝟙 R)).hom ≫ a ◁ ((ρ_ b).hom ≫ (λ_ b).inv) ≫ (α_ a (𝟙 Q) b).inv ≫
            ((ρ_ a).hom ≫ (λ_ a).inv) ▷ b ≫ (α_ (𝟙 P) a b).hom = (ρ_ (a ≫ b)).hom ≫ (λ_ (a ≫ b)).inv from
          fun a b => by bicategory]
      simp only [Category.assoc]
      rw [rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality, Iso.hom_inv_id_assoc]
  | _, _, .assoc s t r => transport_comp_assoc f g s t r
  | _, _, .assocInv s t r => transport_comp_assocInv f g s t r
  | _, _, .braid s t => transport_comp_braid f g s t
  | _, _, .comp u v => by
      simp only [Word.transport]
      rw [Word.transport_comp f g u, Word.transport_comp f g v]
      exact squarePaste_hcomp (Obj.homComp f g _) (Obj.homComp f g _) (Obj.homComp f g _) (Word.transport f u)
        (Word.transport g u) (Word.transport f v) (Word.transport g v)
  | _, _, .whiskerL p u => transport_comp_whiskerL f g p u (Word.transport_comp f g u)
  | _, _, .whiskerR u q => transport_comp_whiskerR f g u q (Word.transport_comp f g u)

/-- The pasting of `b_{(f,U)}` then `b_{(U,g)}` is `b_{(f,g)}` read through the merging of the two blocks
(`blockUnitMerge f g` in front, `unitBlockMerge g f` behind): `braidNat_comp` at `(f ⊙ U, U ⊙ g)` and `braidNat_natural`
at the unitors. -/
theorem braidNat_paste_unit₁ {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    squarePaste (braidNat f (𝟙 Y)) (braidNat (𝟙 X') g) =
      whiskerRightIso (blockUnitMerge f g) (braid X' Y') ≪≫ braidNat f g ≪≫
        whiskerLeftIso (braid X Y) (unitBlockMerge g f).symm := by
  have h := braidNat_comp f (𝟙 X') (𝟙 Y) g
  have hn := braidNat_natural (ρ_ f).hom (λ_ g).hom
  rw [← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom] at hn
  ext
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at h'
  have hn' : (braidNat (f ≫ 𝟙 X') (𝟙 Y ≫ g)).hom = ((tensorFun B).map₂Iso (Iso.prod (ρ_ f) (λ_ g))).hom ▷ braid X' Y' ≫ (braidNat f g).hom ≫ braid X Y ◁ ((tensorFun B).map₂Iso (Iso.prod (λ_ g) (ρ_ f))).inv := by
    rw [← cancel_mono (braid X Y ◁ ((tensorFun B).map₂Iso (Iso.prod (λ_ g) (ρ_ f))).hom)]
    simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
    exact hn.symm
  have e₁ : (blockUnitMerge f g).hom = ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)).inv ≫ ((tensorFun B).map₂Iso (Iso.prod (ρ_ f) (λ_ g))).hom := rfl
  have e₂ : (unitBlockMerge g f).inv = ((tensorFun B).map₂Iso (Iso.prod (λ_ g) (ρ_ f))).inv ≫ ((tensorFun B).mapComp (𝟙 Y ×ₘ f) (g ×ₘ 𝟙 X')).hom := rfl
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [e₁, e₂, comp_whiskerRight, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← cancel_epi (((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)).hom ▷ braid X' Y'), ← cancel_mono (braid X Y ◁ ((tensorFun B).mapComp (𝟙 Y ×ₘ f) (g ×ₘ 𝟙 X')).inv)]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv,
    Category.comp_id]
  rw [← h', hn']

/-- The pasting of `b_{(U,g)}` then `b_{(f,U)}` is `b_{(f,g)}` read through the other merging (`unitBlockMerge f g`
in front, `blockUnitMerge g f` behind). -/
theorem braidNat_paste_unit₂ {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    squarePaste (braidNat (𝟙 X) g) (braidNat f (𝟙 Y')) =
      whiskerRightIso (unitBlockMerge f g) (braid X' Y') ≪≫ braidNat f g ≪≫
        whiskerLeftIso (braid X Y) (blockUnitMerge g f).symm := by
  have h := braidNat_comp (𝟙 X) f g (𝟙 Y')
  have hn := braidNat_natural (λ_ f).hom (ρ_ g).hom
  rw [← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom, ← Iso.prod_hom, ← PrelaxFunctor.map₂Iso_hom] at hn
  ext
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at h'
  have hn' : (braidNat (𝟙 X ≫ f) (g ≫ 𝟙 Y')).hom = ((tensorFun B).map₂Iso (Iso.prod (λ_ f) (ρ_ g))).hom ▷ braid X' Y' ≫ (braidNat f g).hom ≫ braid X Y ◁ ((tensorFun B).map₂Iso (Iso.prod (ρ_ g) (λ_ f))).inv := by
    rw [← cancel_mono (braid X Y ◁ ((tensorFun B).map₂Iso (Iso.prod (ρ_ g) (λ_ f))).hom)]
    simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
    exact hn.symm
  have e₁ : (unitBlockMerge f g).hom = ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')).inv ≫ ((tensorFun B).map₂Iso (Iso.prod (λ_ f) (ρ_ g))).hom := rfl
  have e₂ : (blockUnitMerge g f).inv = ((tensorFun B).map₂Iso (Iso.prod (ρ_ g) (λ_ f))).inv ≫ ((tensorFun B).mapComp (g ×ₘ 𝟙 X) (𝟙 Y' ×ₘ f)).hom := rfl
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [e₁, e₂, comp_whiskerRight, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← cancel_epi (((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')).hom ▷ braid X' Y'), ← cancel_mono (braid X Y ◁ ((tensorFun B).mapComp (g ×ₘ 𝟙 X) (𝟙 Y' ×ₘ f)).inv)]
  simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_hom_inv,
    Category.comp_id]
  rw [← h', hn']

/-- **Two events on the two strands of a braiding cross it in either order**: the two pastings of `b_{(f,U)}` and
`b_{(U,g)}` agree up to the interchange `blockInterchange` of the two blocks before and after the crossing. -/
theorem braidNat_interchange_paste {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    whiskerRightIso (blockInterchange f g) (braid X' Y') ≪≫ squarePaste (braidNat f (𝟙 Y)) (braidNat (𝟙 X') g) =
      squarePaste (braidNat (𝟙 X) g) (braidNat f (𝟙 Y')) ≪≫ whiskerLeftIso (braid X Y) (blockInterchange g f).symm := by
  rw [braidNat_paste_unit₁, braidNat_paste_unit₂]
  ext
  simp [blockInterchange]

end WordTransport

section HomIdIso

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- `homIdIso` at a strand `Y`: trivial. -/
theorem Obj.homIdIso_atom_some (X Y : B) : Obj.homIdIso X (Obj.atom (some Y)) = Iso.refl (𝟙 Y) := rfl

/-- `homIdIso` at the hole: trivial. -/
theorem Obj.homIdIso_atom_none (X : B) : Obj.homIdIso X (Obj.atom (none : Option B)) = Iso.refl (𝟙 X) := rfl

/-- `homIdIso` at a strand `Y` tensored with a word: the nested removal `tensorIdNest`. -/
theorem Obj.homIdIso_tensor_some (X Y : B) (t : Obj (Option B)) :
    Obj.homIdIso X (Obj.tensor (Obj.atom (some Y)) t) =
      MonoidalBicategory.tensorIdNest Y (Obj.homIdIso X t) := rfl

/-- `homIdIso` at the hole tensored with a word: the nested removal `tensorIdNest`. -/
theorem Obj.homIdIso_tensor_none (X : B) (t : Obj (Option B)) :
    Obj.homIdIso X (Obj.tensor (Obj.atom (none : Option B)) t) =
      MonoidalBicategory.tensorIdNest X (Obj.homIdIso X t) := rfl

end HomIdIso

section TransportConj

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- A transport along the identity, read backwards and conjugated by conversions of the two boxes (the shape of
the generated bricks that carry the box across a crossing: convert the box to the strand-wise form, transport
backwards, convert back), is the inverse unit swap for the composed removals (`Word.transport_id`,
`MonoidalBicategory.unitSwapIso_symm_conj`). -/
theorem Word.transport_id_symm_conj (X : B) {s t : Obj (Option B)} (w : Word s t)
    {e₀ : (s.fill X).eval ⟶ (s.fill X).eval} {e₀' : (t.fill X).eval ⟶ (t.fill X).eval} (φ : e₀ ≅ s.hom (𝟙 X))
    (φ' : e₀' ≅ t.hom (𝟙 X)) :
    whiskerLeftIso (w.fill X).eval φ' ≪≫ (Word.transport (𝟙 X) w).symm ≪≫ whiskerRightIso φ.symm (w.fill X).eval =
      (MonoidalBicategory.unitSwapIso (φ ≪≫ Obj.homIdIso X s) (φ' ≪≫ Obj.homIdIso X t) (w.fill X).eval).symm := by
  rw [Word.transport_id, MonoidalBicategory.unitSwapIso_symm_conj]

end TransportConj

section CrossComm

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The block crossing `⟦Z ▷ W⟧ = a• ⊙ (b_{Z,W} ⊗ U_T) ⊙ a : Z ⊗ (W ⊗ T) ⟶ W ⊗ (Z ⊗ T)` as a 1-cell. -/
abbrev blockCross (Z W T : B) : Z ⊗ (W ⊗ T) ⟶ W ⊗ (Z ⊗ T) :=
  assocInv Z W T ≫ ((braid Z W ⊗ₘ 𝟙 T) ≫ assoc W Z T)

/-- The block crossing `⟦Z ▷ W⟧ = a• ⊙ (b_{Z,W} ⊗ U_T) ⊙ a` of the strand `Z` over the strand `W` past the rest `T`, as a
word with the hole on `W` (the second event's strand). -/
def crossWordW (Z T : B) :
    Word (Obj.tensor (Obj.atom (some Z)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some T))))
      (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some Z)) (Obj.atom (some T)))) :=
  Word.comp (Word.assocInv (Obj.atom (some Z)) (Obj.atom none) (Obj.atom (some T)))
    (Word.comp (Word.whiskerR (Word.braid (Obj.atom (some Z)) (Obj.atom none)) (Obj.atom (some T)))
      (Word.assoc (Obj.atom none) (Obj.atom (some Z)) (Obj.atom (some T))))

/-- The same block crossing with the hole on the strand `T` (the first event's strand). -/
def crossWordT (Z W : B) :
    Word (Obj.tensor (Obj.atom (some Z)) (Obj.tensor (Obj.atom (some W)) (Obj.atom (none : Option B))))
      (Obj.tensor (Obj.atom (some W)) (Obj.tensor (Obj.atom (some Z)) (Obj.atom (none : Option B)))) :=
  Word.comp (Word.assocInv (Obj.atom (some Z)) (Obj.atom (some W)) (Obj.atom none))
    (Word.comp (Word.whiskerR (Word.braid (Obj.atom (some Z)) (Obj.atom (some W))) (Obj.atom none))
      (Word.assoc (Obj.atom (some W)) (Obj.atom (some Z)) (Obj.atom none)))

/-- The same block crossing with the hole on the strand `Z` (the crossing strand). -/
def crossWordZ (W T : B) :
    Word (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some W)) (Obj.atom (some T))))
      (Obj.tensor (Obj.atom (some W)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some T)))) :=
  Word.comp (Word.assocInv (Obj.atom none) (Obj.atom (some W)) (Obj.atom (some T)))
    (Word.comp (Word.whiskerR (Word.braid (Obj.atom none) (Obj.atom (some W))) (Obj.atom (some T)))
      (Word.assoc (Obj.atom (some W)) (Obj.atom none) (Obj.atom (some T))))

example (Z W T : B) : ((crossWordW Z T).fill W).eval = blockCross Z W T := rfl
example (Z W T : B) : ((crossWordT Z W).fill T).eval = blockCross Z W T := rfl
example (Z W T : B) : ((crossWordZ W T).fill Z).eval = blockCross Z W T := rfl

/-- The pseudonaturality square of the block crossing at the 1-cells `z`, `w`, `t` on its three strands:
`(z ⊗ (w ⊗ t)) ⊙ ⟦Z' ▷ W'⟧ ≅ ⟦Z ▷ W⟧ ⊙ (w ⊗ (z ⊗ t))`, the squares of the three letters pasted (`compNat`). The transport
of an event across the crossing word is this square with units on the other strands (`transport_crossWordW`,
`transport_crossWordT`, `transport_crossWordZ`). -/
def crossNat {Z Z' W W' T T' : B} (z : Z ⟶ Z') (w : W ⟶ W') (t : T ⟶ T') :
    (z ⊗ₘ (w ⊗ₘ t)) ≫ blockCross Z' W' T' ≅ blockCross Z W T ≫ (w ⊗ₘ (z ⊗ₘ t)) :=
  compNat (assocInvNat z w t) (compNat (whiskerNatRight (braidNat z w) t) (assocNat w z t))

theorem transport_crossWordW (Z T : B) {W W' : B} (g : W ⟶ W') :
    Word.transport g (crossWordW Z T) = crossNat (𝟙 Z) g (𝟙 T) := rfl

theorem transport_crossWordT (Z W : B) {T T' : B} (f : T ⟶ T') :
    Word.transport f (crossWordT Z W) = crossNat (𝟙 Z) (𝟙 W) f := rfl

theorem transport_crossWordZ (W T : B) {Z Z' : B} (h : Z ⟶ Z') :
    Word.transport h (crossWordZ W T) = crossNat h (𝟙 W) (𝟙 T) := rfl

/-- The interchange of a block `g` on the first factor with a cell `φ` on the second factor whose idle companions
`i`, `i'` are given with the swap `σ : φ ⊙ i' ≅ i ⊙ φ` (strand-wise identities, `tlComp₂₂ Z (ρ ; l⁻¹)`):
`(U_W ⊗ φ) ⊙ (g ⊗ i') ≅ (g ⊗ i) ⊙ (U_{W'} ⊗ φ)`; `blockInterchange g f` is the case `i = U`, `σ = r ; l⁻¹`. -/
def blockInterchangeIdle {W W' R R' : B} (g : W ⟶ W') {φ : R ⟶ R'} {i : R ⟶ R} {i' : R' ⟶ R'}
    (σ : φ ≫ i' ≅ i ≫ φ) : (𝟙 W ⊗ₘ φ) ≫ (g ⊗ₘ i') ≅ (g ⊗ₘ i) ≫ (𝟙 W' ⊗ₘ φ) :=
  postNat (tensorFun B) (Iso.prod (λ_ g ≪≫ (ρ_ g).symm) σ)

variable {Z Zf Zg Zfg W Wf Wg Wfg T Tf Tg Tfg : B} {z₁ : Z ⟶ Zf} {z₂ : Zf ⟶ Zfg} {z₂' : Z ⟶ Zg} {z₁' : Zg ⟶ Zfg}
  {w₁ : W ⟶ Wf} {w₂ : Wf ⟶ Wfg} {w₂' : W ⟶ Wg} {w₁' : Wg ⟶ Wfg} {t₁ : T ⟶ Tf} {t₂ : Tf ⟶ Tfg} {t₂' : T ⟶ Tg}
  {t₁' : Tg ⟶ Tfg}

/-- The letter `a•` of the crossing under two events on the three strands: the pastings of its naturality squares in
the two orders agree up to the interchanges carried through `Z ⊗ (W ⊗ T)` before and `(Z ⊗ W) ⊗ T` after
(`StrongTrans.squarePaste_comm` for `a•`, `postNat_assocTarget`, `postNat_assocSource`). -/
theorem crossLetter_assocInv (θz : z₁ ≫ z₂ ≅ z₂' ≫ z₁') (θw : w₁ ≫ w₂ ≅ w₂' ≫ w₁') (θt : t₁ ≫ t₂ ≅ t₂' ≫ t₁') :
    whiskerRightIso (nestedInterchangeR θz θw θt).symm (assocInv Zfg Wfg Tfg) ≪≫
        squarePaste (assocInvNat z₁ w₁ t₁) (assocInvNat z₂ w₂ t₂) =
      squarePaste (assocInvNat z₂' w₂' t₂') (assocInvNat z₁' w₁' t₁') ≪≫
        whiskerLeftIso (assocInv Z W T) (nestedInterchangeL θz θw θt).symm := by
  have h := StrongTrans.squarePaste_comm (assocEquiv B).inv
    (Iso.prod θz (Iso.prod θw θt) :
      (z₁ ×ₘ (w₁ ×ₘ t₁)) ≫ (z₂ ×ₘ (w₂ ×ₘ t₂)) ≅ (z₂' ×ₘ (w₂' ×ₘ t₂')) ≫ (z₁' ×ₘ (w₁' ×ₘ t₁')))
  rw [postNat_assocTarget, postNat_assocSource] at h
  exact h

/-- The letter `b ⊗ U` of the crossing under two events on the three strands: on the braided pair the naturality
squares of `b` commute up to the carried interchanges (`StrongTrans.squarePaste_comm` for `b`, `postNat_braidTarget`),
on the third strand the unit squares commute (`idNat_squarePaste_comm`), and `⊗` carries the pair
(`postNat_squarePaste_comm`). -/
theorem crossLetter_braid (θz : z₁ ≫ z₂ ≅ z₂' ≫ z₁') (θw : w₁ ≫ w₂ ≅ w₂' ≫ w₁') (θt : t₁ ≫ t₂ ≅ t₂' ≫ t₁') :
    whiskerRightIso (nestedInterchangeL θz θw θt).symm (braid Zfg Wfg ⊗ₘ 𝟙 Tfg) ≪≫
        squarePaste (whiskerNatRight (braidNat z₁ w₁) t₁) (whiskerNatRight (braidNat z₂ w₂) t₂) =
      squarePaste (whiskerNatRight (braidNat z₂' w₂') t₂') (whiskerNatRight (braidNat z₁' w₁') t₁') ≪≫
        whiskerLeftIso (braid Z W ⊗ₘ 𝟙 T) (nestedInterchangeL θw θz θt).symm := by
  have hb := StrongTrans.squarePaste_comm (braidEquiv B).hom
    (Iso.prod θz θw : (z₁ ×ₘ w₁) ≫ (z₂ ×ₘ w₂) ≅ (z₂' ×ₘ w₂') ≫ (z₁' ×ₘ w₁'))
  rw [postNat_braidTarget] at hb
  have hu := idNat_squarePaste_comm θt
  have k := postNat_squarePaste_comm (tensorFun B)
    (σ := (Iso.prod (braidNat z₁ w₁) (idNat t₁) :
      ((z₁ ⊗ₘ w₁) ×ₘ t₁) ≫ (braid Zf Wf ×ₘ 𝟙 Tf) ≅ (braid Z W ×ₘ 𝟙 T) ≫ ((w₁ ⊗ₘ z₁) ×ₘ t₁)))
    (τ' := (Iso.prod (braidNat z₂ w₂) (idNat t₂) :
      ((z₂ ⊗ₘ w₂) ×ₘ t₂) ≫ (braid Zfg Wfg ×ₘ 𝟙 Tfg) ≅ (braid Zf Wf ×ₘ 𝟙 Tf) ≫ ((w₂ ⊗ₘ z₂) ×ₘ t₂)))
    (τ := (Iso.prod (braidNat z₂' w₂') (idNat t₂') :
      ((z₂' ⊗ₘ w₂') ×ₘ t₂') ≫ (braid Zg Wg ×ₘ 𝟙 Tg) ≅ (braid Z W ×ₘ 𝟙 T) ≫ ((w₂' ⊗ₘ z₂') ×ₘ t₂')))
    (σ' := (Iso.prod (braidNat z₁' w₁') (idNat t₁') :
      ((z₁' ⊗ₘ w₁') ×ₘ t₁') ≫ (braid Zfg Wfg ×ₘ 𝟙 Tfg) ≅ (braid Zg Wg ×ₘ 𝟙 Tg) ≫ ((w₁' ⊗ₘ z₁') ×ₘ t₁')))
    (I₁ := (Iso.prod (postNat (tensorFun B)
        (Iso.prod θz θw : (z₁ ×ₘ w₁) ≫ (z₂ ×ₘ w₂) ≅ (z₂' ×ₘ w₂') ≫ (z₁' ×ₘ w₁'))) θt :
      ((z₁ ⊗ₘ w₁) ×ₘ t₁) ≫ ((z₂ ⊗ₘ w₂) ×ₘ t₂) ≅ ((z₂' ⊗ₘ w₂') ×ₘ t₂') ≫ ((z₁' ⊗ₘ w₁') ×ₘ t₁')))
    (I₂ := (Iso.prod (postNat (tensorFun B)
        (Iso.prod θw θz : (w₁ ×ₘ z₁) ≫ (w₂ ×ₘ z₂) ≅ (w₂' ×ₘ z₂') ≫ (w₁' ×ₘ z₁'))) θt :
      ((w₁ ⊗ₘ z₁) ×ₘ t₁) ≫ ((w₂ ⊗ₘ z₂) ×ₘ t₂) ≅ ((w₂' ⊗ₘ z₂') ×ₘ t₂') ≫ ((w₁' ⊗ₘ z₁') ×ₘ t₁')))
    (Iso.ext (Prod.ext (congrArg Iso.hom hb) (congrArg Iso.hom hu)))
  exact k

/-- The letter `a` of the crossing under two events on the three strands (`StrongTrans.squarePaste_comm` for `a`,
`postNat_assocSource`, `postNat_assocTarget`). -/
theorem crossLetter_assoc (θz : z₁ ≫ z₂ ≅ z₂' ≫ z₁') (θw : w₁ ≫ w₂ ≅ w₂' ≫ w₁') (θt : t₁ ≫ t₂ ≅ t₂' ≫ t₁') :
    whiskerRightIso (nestedInterchangeL θw θz θt).symm (assoc Wfg Zfg Tfg) ≪≫
        squarePaste (assocNat w₁ z₁ t₁) (assocNat w₂ z₂ t₂) =
      squarePaste (assocNat w₂' z₂' t₂') (assocNat w₁' z₁' t₁') ≪≫
        whiskerLeftIso (assoc W Z T) (nestedInterchangeR θw θz θt).symm := by
  have h := StrongTrans.squarePaste_comm (assocEquiv B).hom
    (Iso.prod θw (Iso.prod θz θt) :
      (w₁ ×ₘ (z₁ ×ₘ t₁)) ≫ (w₂ ×ₘ (z₂ ×ₘ t₂)) ≅ (w₂' ×ₘ (z₂' ×ₘ t₂')) ≫ (w₁' ×ₘ (z₁' ×ₘ t₁')))
  rw [postNat_assocSource, postNat_assocTarget] at h
  exact h

/-- **Two events cross `⟦Z ▷ W⟧` in either order.** For two events spread over the three strands of the block
crossing, `(z₁, w₁, t₁)` then `(z₂, w₂, t₂)`, interchanged strand by strand by `θz`, `θw`, `θt` into `(z₂', w₂', t₂')`
then `(z₁', w₁', t₁')`, the two pastings of the crossing's pseudonaturality squares agree up to the interchanges before
(on `Z ⊗ (W ⊗ T)`) and after the crossing (on `W ⊗ (Z ⊗ T)`): the three letter commutations `crossLetter_assocInv`,
`crossLetter_braid`, `crossLetter_assoc` pasted by `squarePaste_hcomp_conj`. -/
theorem crossNat_squarePaste_comm (θz : z₁ ≫ z₂ ≅ z₂' ≫ z₁') (θw : w₁ ≫ w₂ ≅ w₂' ≫ w₁')
    (θt : t₁ ≫ t₂ ≅ t₂' ≫ t₁') :
    whiskerRightIso (nestedInterchangeR θz θw θt).symm (blockCross Zfg Wfg Tfg) ≪≫
        squarePaste (crossNat z₁ w₁ t₁) (crossNat z₂ w₂ t₂) =
      squarePaste (crossNat z₂' w₂' t₂') (crossNat z₁' w₁' t₁') ≪≫
        whiskerLeftIso (blockCross Z W T) (nestedInterchangeR θw θz θt).symm :=
  squarePaste_hcomp_conj (assocInvNat z₁ w₁ t₁) (assocInvNat z₁' w₁' t₁') (assocInvNat z₂' w₂' t₂')
    (assocInvNat z₂ w₂ t₂)
    (compNat (whiskerNatRight (braidNat z₁ w₁) t₁) (assocNat w₁ z₁ t₁))
    (compNat (whiskerNatRight (braidNat z₁' w₁') t₁') (assocNat w₁' z₁' t₁'))
    (compNat (whiskerNatRight (braidNat z₂' w₂') t₂') (assocNat w₂' z₂' t₂'))
    (compNat (whiskerNatRight (braidNat z₂ w₂) t₂) (assocNat w₂ z₂ t₂)) _ _ _
    (crossLetter_assocInv θz θw θt)
    (squarePaste_hcomp_conj (whiskerNatRight (braidNat z₁ w₁) t₁) (whiskerNatRight (braidNat z₁' w₁') t₁')
      (whiskerNatRight (braidNat z₂' w₂') t₂') (whiskerNatRight (braidNat z₂ w₂) t₂)
      (assocNat w₁ z₁ t₁) (assocNat w₁' z₁' t₁') (assocNat w₂' z₂' t₂') (assocNat w₂ z₂ t₂) _ _ _
      (crossLetter_braid θz θw θt) (crossLetter_assoc θz θw θt))

/-- **Two events on the strands `T` and `W` cross `⟦Z ▷ W⟧` in either order** (the (T-hole, W-hole) form, for a
box `f : T ⟶ T'` on the rest and `g : W ⟶ W'` on the braided strand): the two pastings of the transports agree up to
the interchange of the two blocks before (`tlComp₂₂ Z (blockInterchange g f)`, on `Z ⊗ (W ⊗ T)`) and after the
crossing (`blockInterchangeIdle g (tlComp₂₂ Z (ρ_ f ≪≫ (λ_ f).symm))`, on `W ⊗ (Z ⊗ T)`);
`crossNat_squarePaste_comm` at the unit swaps `(l;r⁻¹ at U_Z, l;r⁻¹ at g, r;l⁻¹ at f)`. -/
theorem transport_cross_comm_TW (Z : B) {W W' T T' : B} (g : W ⟶ W') (f : T ⟶ T') :
    whiskerRightIso (tlComp₂₂ Z (blockInterchange g f)).symm ((crossWordW Z T').fill W').eval ≪≫
        squarePaste (Word.transport f (crossWordT Z W)) (Word.transport g (crossWordW Z T')) =
      squarePaste (Word.transport g (crossWordW Z T)) (Word.transport f (crossWordT Z W')) ≪≫
        whiskerLeftIso ((crossWordW Z T).fill W).eval
          (blockInterchangeIdle g (tlComp₂₂ Z (ρ_ f ≪≫ (λ_ f).symm))).symm := by
  have h := crossNat_squarePaste_comm (λ_ (𝟙 Z) ≪≫ (ρ_ (𝟙 Z)).symm) (λ_ g ≪≫ (ρ_ g).symm) (ρ_ f ≪≫ (λ_ f).symm)
  have e₁ : nestedInterchangeR (λ_ (𝟙 Z) ≪≫ (ρ_ (𝟙 Z)).symm) (λ_ g ≪≫ (ρ_ g).symm) (ρ_ f ≪≫ (λ_ f).symm) =
      tlComp₂₂ Z (blockInterchange g f) := by
    rw [tlComp₂₂_eq_postNat, blockInterchange_eq_postNat]; rfl
  have e₃ : nestedInterchangeR (λ_ g ≪≫ (ρ_ g).symm) (λ_ (𝟙 Z) ≪≫ (ρ_ (𝟙 Z)).symm) (ρ_ f ≪≫ (λ_ f).symm) =
      blockInterchangeIdle g (tlComp₂₂ Z (ρ_ f ≪≫ (λ_ f).symm)) := by
    rw [tlComp₂₂_eq_postNat]; rfl
  rw [e₁, e₃] at h
  exact h

/-- **Two events on the strands `Z` and `W` cross `⟦Z ▷ W⟧` in either order** (the (Z-hole, W-hole) form, for a
box `h : Z ⟶ Z'` on the crossing strand and `g : W ⟶ W'` on the braided strand): the interchanges before and after are
`whiskerNatLeft h (whiskerNatRight (l_g ; r_g⁻¹) U_T)` on `Z ⊗ (W ⊗ T)` and
`blockInterchangeIdle g (whiskerNatRight (r_h ; l_h⁻¹) U_T)` on `W ⊗ (Z ⊗ T)`; `crossNat_squarePaste_comm` at the unit
swaps `(r;l⁻¹ at h, l;r⁻¹ at g, r;l⁻¹ at U_T)`. -/
theorem transport_cross_comm_ZW (T : B) {Z Z' W W' : B} (h : Z ⟶ Z') (g : W ⟶ W') :
    whiskerRightIso (whiskerNatLeft h (whiskerNatRight (λ_ g ≪≫ (ρ_ g).symm) (𝟙 T))).symm
          ((crossWordW Z' T).fill W').eval ≪≫
        squarePaste (Word.transport h (crossWordZ W T)) (Word.transport g (crossWordW Z' T)) =
      squarePaste (Word.transport g (crossWordW Z T)) (Word.transport h (crossWordZ W' T)) ≪≫
        whiskerLeftIso ((crossWordW Z T).fill W).eval
          (blockInterchangeIdle g (whiskerNatRight (ρ_ h ≪≫ (λ_ h).symm) (𝟙 T))).symm :=
  crossNat_squarePaste_comm (ρ_ h ≪≫ (λ_ h).symm) (λ_ g ≪≫ (ρ_ g).symm) (ρ_ (𝟙 T) ≪≫ (λ_ (𝟙 T)).symm)

end CrossComm

end BraidedMonoidalBicategory

end Cattrace
