import Cattrace.Bicategory.Monoidal.SlotUnitForms.BoxAcrossCross
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SlideTailNat
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpNaturality
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex

/-!
# Transport along a word with two holes

The walk blocks of the right identity whose box sits on a strand other than the hole of the crossing word (G4's
`g1eRASq34Blk363`, and the blocks of words 21 and 25) need the hexagon of two movers on *different* strands passing the same
coherence word: the box `P` on its own strand and the letter `β3core` on the tail of the β4 crossing. `Word.transport` has one
hole, so this part reads such a word as a word over `Obj (Option (Option B))` with two holes, the inner one `Obj.atom (some none)`
for the box and the outer one `Obj.atom none` for the second mover, filled by `Obj.fill₂ X σ` (the outer hole by a hole-free
stacking `σ`, so that G4's refinement of the tail into strands is literal):

* `Obj.homI`, `Word.transportI`: the inner mover's 1-cell on the strands and its transport along the word, definitionally
  `Word.transport f` of the one-hole word with `σ`'s strands as atoms on a concrete word;
* `Obj.homO`, `Word.transportO`: the outer mover's 1-cell and transport, definitionally `Word.transport g` of the one-hole word
  whose hole is the outer one;
* `Obj.swap₂`: the interchange of the two movers on the strands (`tlComp₂₂` on an atom tensored in front, as G4 writes it);
* `transport₂_hex`: the two-mover hexagon, by induction on the word (`IsModif.interchange` at the letters,
  `IsModif.compNatPaste` at a composite, `IsModif.prod`/`IsModif.postNatSq` at the whiskerings);
* `blockInterchange_paste_swapH`, `blockInterchange_split_splitH`: the naturality of `blockInterchange f (−)` in the letter,
  in the shapes of `swap_rest_of_inv` and `split_rest_of_inv` (Steps A and B of those blocks).

Version 2 adds the bridges to G4's walk cells: `kernel_rfl` (an equality closed by the kernel's definitional check, for the
identification of G4's `Word.transport` cells with `Word.transportI`/`Word.transportO` on a long word), the unit-swap form of
`Obj.swap₂` on box tails (`BoxTail`), G4's merge shape `Obj.idMerge`/`BoxTail.merge`/`BoxCross.merge`, and G4's interchange
cell `BoxCross.cell` as `Obj.swap₂` conjugated by the merges (`BoxCross.cell_symm_eq`), with the two hexagon squares in the
walk's cells (`BoxCross.compNat_carry`, `BoxCross.carry_compNat`).
-/

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

open Lean Elab Tactic Meta in
/-- Close an equality goal `a = b` by `Eq.refl a` when the kernel finds `a` and `b` definitionally equal.
The elaborator's `isDefEq` is skipped (it does not cache the reductions of terms with free variables, which
makes the comparison of two `Word.transport`-cells on a long word quadratic); the kernel re-checks the proof
term `Eq.refl a` at declaration time, so nothing is trusted. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let t ← instantiateMVars (← goal.getType)
    let some (_, a, b) := t.eq? | throwError "kernel_rfl: the goal is not an equality"
    let a ← instantiateMVars a
    let b ← instantiateMVars b
    match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
    | .ok true => goal.assign (← mkEqRefl a)
    | .ok false => throwError "kernel_rfl: the sides are not definitionally equal"
    | .error e => throwError "kernel_rfl: kernel exception: {e.toMessageData (← getOptions)}"


namespace Cattrace.MonoidalBicategory

section Mono

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-! ### Interchange with a letter is natural in the letter (Steps A and B of the walk blocks whose box is on another strand) -/

/-- The paste of two interchanges of `f` with consecutive letters, as the interchange with the composite letter. -/
theorem squarePaste_blockInterchange_hom {X X' Y Y₁ Y' : B} (f : X ⟶ X') (g₁ : Y ⟶ Y₁) (g₂ : Y₁ ⟶ Y') :
    (squarePaste (blockInterchange f g₁) (blockInterchange f g₂)).hom =
      (tensorLeftComp X g₁ g₂).hom ▷ (f ⊗ₘ 𝟙 Y') ≫ (blockInterchange f (g₁ ≫ g₂)).hom ≫
        (f ⊗ₘ 𝟙 Y) ◁ (tensorLeftComp X' g₁ g₂).inv := by
  rw [blockInterchange_comp_right]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
    hom_inv_whiskerRight_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]

/-- **Interchange with a letter is natural in the letter, swap shape**: a 2-cell `θ : g₁ ⊙ g₂ ≅ g₁' ⊙ g₂'` between two-letter
words passes the interchanges of `f` with the letters (`blockInterchange_natural_right`), in the shape `swap_rest_of_inv`
and `tlComp_lift_swap` consume. -/
theorem blockInterchange_paste_swapH {X X' Y Y₁ Y₁' Y' : B} (f : X ⟶ X') {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'} {g₁' : Y ⟶ Y₁'}
    {g₂' : Y₁' ⟶ Y'} (θ : g₁ ≫ g₂ ≅ g₁' ≫ g₂') :
    (tlComp₂₂ X θ).hom ▷ (f ⊗ₘ 𝟙 Y') ≫ (squarePaste (blockInterchange f g₁') (blockInterchange f g₂')).hom =
      (squarePaste (blockInterchange f g₁) (blockInterchange f g₂)).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ (tlComp₂₂ X' θ).hom := by
  rw [squarePaste_blockInterchange_hom, squarePaste_blockInterchange_hom]
  simp only [tlComp₂₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
  rw [← Category.assoc ((blockInterchange f (g₁ ≫ g₂)).hom), ← blockInterchange_natural_right, Category.assoc]

/-- **Interchange with a letter is natural in the letter, split shape**: a splitting `θ : g ≅ g₁ ⊙ g₂` of a letter passes
the interchange of `f` with it, in the shape `split_rest_of_inv` and `tlComp_lift_split` consume. -/
theorem blockInterchange_split_splitH {X X' Y Y₁ Y' : B} (f : X ⟶ X') {g : Y ⟶ Y'} {g₁ : Y ⟶ Y₁} {g₂ : Y₁ ⟶ Y'}
    (θ : g ≅ g₁ ≫ g₂) :
    (tlComp₁₂ X θ).hom ▷ (f ⊗ₘ 𝟙 Y') ≫ (squarePaste (blockInterchange f g₁) (blockInterchange f g₂)).hom =
      (blockInterchange f g).hom ≫ (f ⊗ₘ 𝟙 Y) ◁ (tlComp₁₂ X' θ).hom := by
  rw [squarePaste_blockInterchange_hom]
  simp only [tlComp₁₂, tlWhisk, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc]
  rw [← Category.assoc ((blockInterchange f g).hom), ← blockInterchange_natural_right, Category.assoc]

end Mono

section Generic

variable {B : Type u} [Bicategory.{w, v} B]

/-- `unitSwapIso` is the unit square `(idNat g).symm` conjugated by the two unit isos. -/
theorem unitSwapIso_eq_conj {X X' : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X') (g : X ⟶ X') :
    unitSwapIso ι ι' g = whiskerRightIso ι g ≪≫ (idNat g).symm ≪≫ whiskerLeftIso g ι'.symm := by
  ext
  simp only [unitSwapIso_hom, Iso.trans_hom, Iso.symm_hom, idNat_inv, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]

/-- A pair of squares whose second square is conjugated on its first source leg and its last target leg. -/
theorem prod_conj_ab {X₁ X₁' Y₁ Y₁' X₂ X₂' Y₂ Y₂' : B} {a₁ : X₁ ⟶ X₁'} {w₁ : X₁' ⟶ Y₁'} {v₁ : X₁ ⟶ Y₁}
    {b₁ : Y₁ ⟶ Y₁'} (ξ₁ : a₁ ≫ w₁ ≅ v₁ ≫ b₁) {a₂ a₀₂ : X₂ ⟶ X₂'} {w₂ : X₂' ⟶ Y₂'} {v₂ : X₂ ⟶ Y₂}
    {b₂ b₀₂ : Y₂ ⟶ Y₂'} (π : a₀₂ ≅ a₂) (κ : b₀₂ ≅ b₂) (ξ₂ : a₂ ≫ w₂ ≅ v₂ ≫ b₂) :
    (Iso.prod ξ₁ (whiskerRightIso π w₂ ≪≫ ξ₂ ≪≫ whiskerLeftIso v₂ κ.symm) :
        (a₁ ×ₘ a₀₂) ≫ (w₁ ×ₘ w₂) ≅ (v₁ ×ₘ v₂) ≫ (b₁ ×ₘ b₀₂)) =
      whiskerRightIso (B := B × B) (Iso.prod (Iso.refl a₁) π) (w₁ ×ₘ w₂) ≪≫
        (Iso.prod ξ₁ ξ₂ : (a₁ ×ₘ a₂) ≫ (w₁ ×ₘ w₂) ≅ (v₁ ×ₘ v₂) ≫ (b₁ ×ₘ b₂)) ≪≫
        whiskerLeftIso (B := B × B) (v₁ ×ₘ v₂) (Iso.prod (Iso.refl b₁) κ).symm := by
  ext <;> simp

end Generic

section Mono

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `⊗` on `(Iso.refl f, ι).symm` is the inverse of `⊗` on `(Iso.refl f, ι)`. -/
theorem map₂Iso_prod_refl_symm' {X X' Y Y' : B} (k : X ⟶ X') {f g : Y ⟶ Y'} (a : f ≅ g) :
    (tensorFun B).map₂Iso (Iso.prod (Iso.refl k) a : (k ×ₘ f) ≅ (k ×ₘ g)).symm =
      ((tensorFun B).map₂Iso (Iso.prod (Iso.refl k) a : (k ×ₘ f) ≅ (k ×ₘ g))).symm :=
  Iso.ext rfl

/-- **The interchange of a box with a unit-swapped mover**: `⊗` on the pair `(idNat f, unitSwapIso ι ι' g)` is
`(blockInterchange f g).symm` conjugated by the merges `⊗(1_f, ι)` and `⊗(1_f, ι')`. -/
theorem postNat_idNat_unitSwapIso {X X' Y Y' : B} (f : X ⟶ X') {e : Y ⟶ Y} {e' : Y' ⟶ Y'} (ι : e ≅ 𝟙 Y)
    (ι' : e' ≅ 𝟙 Y') (g : Y ⟶ Y') :
    postNat (tensorFun B) (Iso.prod (idNat f) (unitSwapIso ι ι' g)) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ι)) (𝟙 X' ⊗ₘ g) ≪≫
        (blockInterchange f g).symm ≪≫
        whiskerLeftIso (𝟙 X ⊗ₘ g) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) ι')).symm := by
  rw [unitSwapIso_eq_conj, prod_conj_ab, ← postNat_whiskerRight, ← postNat_whiskerLeft,
    BraidedMonoidalBicategory.blockInterchange_symm_eq_postNat, map₂Iso_prod_refl_symm']

end Mono

end Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
open MonoidalBicategory

/-! ## Words with two holes

A word over `Obj (Option (Option B))` has two holes: the outer `Obj.atom none` and the inner `Obj.atom (some none)`. We fill the
inner hole with an object `X` and the outer hole with a hole-free stacking `σ : Obj B` (a tree of atoms, so that the mover on the
outer hole may be refined into several strands, as G4's words are). -/

/-- Fill the inner hole with `X` and the outer hole with the stacking `σ`. -/
def Obj.fill₂ : Obj (Option (Option B)) → B → Obj B → Obj B
  | .atom none, _, σ => σ
  | .atom (some none), X, _ => .atom X
  | .atom (some (some Y)), _, _ => .atom Y
  | .tensor s t, X, σ => .tensor (s.fill₂ X σ) (t.fill₂ X σ)

/-- Fill the two holes of a word. -/
def Word.fill₂ : ∀ {s t : Obj (Option (Option B))}, Word s t → (X : B) → (σ : Obj B) → Word (s.fill₂ X σ) (t.fill₂ X σ)
  | _, _, .id s, X, σ => .id (s.fill₂ X σ)
  | _, _, .assoc s t r, X, σ => .assoc (s.fill₂ X σ) (t.fill₂ X σ) (r.fill₂ X σ)
  | _, _, .assocInv s t r, X, σ => .assocInv (s.fill₂ X σ) (t.fill₂ X σ) (r.fill₂ X σ)
  | _, _, .braid s t, X, σ => .braid (s.fill₂ X σ) (t.fill₂ X σ)
  | _, _, .comp f g, X, σ => .comp (f.fill₂ X σ) (g.fill₂ X σ)
  | _, _, .whiskerL p f, X, σ => .whiskerL (p.fill₂ X σ) (f.fill₂ X σ)
  | _, _, .whiskerR f q, X, σ => .whiskerR (f.fill₂ X σ) (q.fill₂ X σ)

/-- The tensor of identities over a stacking (the mover of a box on the other strands). -/
def Obj.idHom : ∀ σ : Obj B, σ.eval ⟶ σ.eval
  | .atom Y => 𝟙 Y
  | .tensor s t => s.idHom ⊗ₘ t.idHom

/-- The tensor of identities over a stacking is the identity, by the unit constraints of `⊗`. -/
noncomputable def Obj.idHomIso : ∀ σ : Obj B, σ.idHom ≅ 𝟙 σ.eval
  | .atom _ => Iso.refl _
  | .tensor s t => (tensorFun B).map₂Iso (Iso.prod s.idHomIso t.idHomIso) ≪≫ (tensorFun B).mapId (s.eval, t.eval)

/-- The inner mover `f` on the strands, the outer hole filled by `σ` (identities on its strands). -/
def Obj.homI {X X' : B} (f : X ⟶ X') (σ : Obj B) : ∀ s : Obj (Option (Option B)), (s.fill₂ X σ).eval ⟶ (s.fill₂ X' σ).eval
  | .atom none => σ.idHom
  | .atom (some none) => f
  | .atom (some (some Y)) => 𝟙 Y
  | .tensor s t => Obj.homI f σ s ⊗ₘ Obj.homI f σ t

/-- The outer mover `g` on the strands, the inner hole filled by `X`. -/
def Obj.homO {σ σ' : Obj B} (g : σ.eval ⟶ σ'.eval) (X : B) :
    ∀ s : Obj (Option (Option B)), (s.fill₂ X σ).eval ⟶ (s.fill₂ X σ').eval
  | .atom none => g
  | .atom (some none) => 𝟙 X
  | .atom (some (some Y)) => 𝟙 Y
  | .tensor s t => Obj.homO g X s ⊗ₘ Obj.homO g X t

/-- The transport of the inner mover along a two-hole word (the outer hole filled by `σ`): on a concrete word it is
definitionally `Word.transport f` of the one-hole word with `σ`'s strands as atoms. -/
noncomputable def Word.transportI {X X' : B} (f : X ⟶ X') (σ : Obj B) :
    ∀ {s t : Obj (Option (Option B))} (w : Word s t), Obj.homI f σ s ≫ (w.fill₂ X' σ).eval ≅ (w.fill₂ X σ).eval ≫ Obj.homI f σ t
  | _, _, .id s => ρ_ (Obj.homI f σ s) ≪≫ (λ_ (Obj.homI f σ s)).symm
  | _, _, .assoc s t r => assocNat (Obj.homI f σ s) (Obj.homI f σ t) (Obj.homI f σ r)
  | _, _, .assocInv s t r => assocInvNat (Obj.homI f σ s) (Obj.homI f σ t) (Obj.homI f σ r)
  | _, _, .braid s t => braidNat (Obj.homI f σ s) (Obj.homI f σ t)
  | _, _, .comp g h =>
      (α_ _ _ _).symm ≪≫ whiskerRightIso (Word.transportI f σ g) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (Word.transportI f σ h) ≪≫ (α_ _ _ _).symm
  | _, _, .whiskerL p g =>
      ((tensorFun B).mapComp (Obj.homI f σ p ×ₘ _) (𝟙 _ ×ₘ _)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (ρ_ (Obj.homI f σ p) ≪≫ (λ_ (Obj.homI f σ p)).symm) (Word.transportI f σ g)) ≪≫
        (tensorFun B).mapComp (𝟙 _ ×ₘ _) (Obj.homI f σ p ×ₘ _)
  | _, _, .whiskerR g q =>
      ((tensorFun B).mapComp (_ ×ₘ Obj.homI f σ q) (_ ×ₘ 𝟙 _)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Word.transportI f σ g) (ρ_ (Obj.homI f σ q) ≪≫ (λ_ (Obj.homI f σ q)).symm)) ≪≫
        (tensorFun B).mapComp (_ ×ₘ 𝟙 _) (_ ×ₘ Obj.homI f σ q)

/-- The transport of the outer mover along a two-hole word (the inner hole filled by `X`): on a concrete word it is
definitionally `Word.transport g` of the one-hole word whose hole is the outer one. -/
noncomputable def Word.transportO {σ σ' : Obj B} (g : σ.eval ⟶ σ'.eval) (X : B) :
    ∀ {s t : Obj (Option (Option B))} (w : Word s t), Obj.homO g X s ≫ (w.fill₂ X σ').eval ≅ (w.fill₂ X σ).eval ≫ Obj.homO g X t
  | _, _, .id s => ρ_ (Obj.homO g X s) ≪≫ (λ_ (Obj.homO g X s)).symm
  | _, _, .assoc s t r => assocNat (Obj.homO g X s) (Obj.homO g X t) (Obj.homO g X r)
  | _, _, .assocInv s t r => assocInvNat (Obj.homO g X s) (Obj.homO g X t) (Obj.homO g X r)
  | _, _, .braid s t => braidNat (Obj.homO g X s) (Obj.homO g X t)
  | _, _, .comp a b =>
      (α_ _ _ _).symm ≪≫ whiskerRightIso (Word.transportO g X a) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (Word.transportO g X b) ≪≫ (α_ _ _ _).symm
  | _, _, .whiskerL p a =>
      ((tensorFun B).mapComp (Obj.homO g X p ×ₘ _) (𝟙 _ ×ₘ _)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (ρ_ (Obj.homO g X p) ≪≫ (λ_ (Obj.homO g X p)).symm) (Word.transportO g X a)) ≪≫
        (tensorFun B).mapComp (𝟙 _ ×ₘ _) (Obj.homO g X p ×ₘ _)
  | _, _, .whiskerR a q =>
      ((tensorFun B).mapComp (_ ×ₘ Obj.homO g X q) (_ ×ₘ 𝟙 _)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Word.transportO g X a) (ρ_ (Obj.homO g X q) ≪≫ (λ_ (Obj.homO g X q)).symm)) ≪≫
        (tensorFun B).mapComp (_ ×ₘ 𝟙 _) (_ ×ₘ Obj.homO g X q)

/-- **The two movers swap on the strands**: the inner mover then the outer one equals the outer then the inner, stacking by
stacking (on an atom tensored in front: `tlComp₂₂`, as G4 writes it; otherwise the tensorator conjugate `postNat`). -/
noncomputable def Obj.swap₂ {X X' : B} {σ σ' : Obj B} (f : X ⟶ X') (g : σ.eval ⟶ σ'.eval) :
    ∀ s : Obj (Option (Option B)), Obj.homI f σ s ≫ Obj.homO g X' s ≅ Obj.homO g X s ≫ Obj.homI f σ' s
  | .atom none => whiskerRightIso σ.idHomIso g ≪≫ (λ_ g ≪≫ (ρ_ g).symm) ≪≫ whiskerLeftIso g σ'.idHomIso.symm
  | .atom (some none) => ρ_ f ≪≫ (λ_ f).symm
  | .atom (some (some Y)) => λ_ (𝟙 Y) ≪≫ (ρ_ (𝟙 Y)).symm
  | .tensor (.atom (some (some Y))) t => tlComp₂₂ Y (Obj.swap₂ f g t)
  | .tensor (.atom none) t => postNat (tensorFun B) (Iso.prod (Obj.swap₂ f g (.atom none)) (Obj.swap₂ f g t))
  | .tensor (.atom (some none)) t => postNat (tensorFun B) (Iso.prod (Obj.swap₂ f g (.atom (some none))) (Obj.swap₂ f g t))
  | .tensor (.tensor s₁ s₂) t => postNat (tensorFun B) (Iso.prod (Obj.swap₂ f g (.tensor s₁ s₂)) (Obj.swap₂ f g t))

theorem Obj.swap₂_tensor {X X' : B} {σ σ' : Obj B} (f : X ⟶ X') (g : σ.eval ⟶ σ'.eval) (s t : Obj (Option (Option B))) :
    Obj.swap₂ f g (.tensor s t) = postNat (tensorFun B) (Iso.prod (Obj.swap₂ f g s) (Obj.swap₂ f g t)) := by
  cases s with
  | atom o =>
    cases o with
    | none => rfl
    | some o' =>
      cases o' with
      | none => rfl
      | some Y => exact tlComp₂₂_eq_postNat Y (Obj.swap₂ f g t)
  | tensor s₁ s₂ => rfl

/-- The `id` letter of the two-mover hexagon: the unit squares of the two movers swap through `swap₂`. -/
theorem transport₂_hex_id {X X' : B} {σ σ' : Obj B} (f : X ⟶ X') (g : σ.eval ⟶ σ'.eval) (s : Obj (Option (Option B))) :
    IsModif (compNat (Obj.swap₂ f g s) (ρ_ (Obj.homI f σ' s) ≪≫ (λ_ (Obj.homI f σ' s)).symm))
      (compNat (ρ_ (Obj.homI f σ s) ≪≫ (λ_ (Obj.homI f σ s)).symm) (Obj.swap₂ f g s))
      (ρ_ (Obj.homO g X' s) ≪≫ (λ_ (Obj.homO g X' s)).symm).hom (ρ_ (Obj.homO g X s) ≪≫ (λ_ (Obj.homO g X s)).symm).hom := by
  unfold IsModif compNat
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- **The two-mover hexagon of a two-hole word**: the inner mover `f` passes the word before or after the outer mover `g`,
intertwined by `swap₂`; the transports of `g` are the modification. By induction on the word: the letters are
`IsModif.interchange` of the associator and braiding equivalences at the product of the swaps, `comp` pastes
(`IsModif.compNatPaste`), the whiskerings carry the unit letter and the inductive hypothesis through `⊗`
(`IsModif.prod`, `IsModif.postNatSq`). -/
theorem transport₂_hex {X X' : B} {σ σ' : Obj B} (f : X ⟶ X') (g : σ.eval ⟶ σ'.eval) :
    ∀ {s t : Obj (Option (Option B))} (w : Word s t),
      IsModif (compNat (Obj.swap₂ f g s) (Word.transportI f σ' w))
        (compNat (Word.transportI f σ w) (Obj.swap₂ f g t))
        (Word.transportO g X' w).hom (Word.transportO g X w).hom
  | _, _, .id s => transport₂_hex_id f g s
  | _, _, .assoc s t r => by
      have h := IsModif.interchange (assocEquiv B).hom
        (Iso.prod (Obj.swap₂ f g s) (Iso.prod (Obj.swap₂ f g t) (Obj.swap₂ f g r)) :
          (Obj.homI f σ s ×ₘ (Obj.homI f σ t ×ₘ Obj.homI f σ r)) ≫ (Obj.homO g X' s ×ₘ (Obj.homO g X' t ×ₘ Obj.homO g X' r)) ≅
            (Obj.homO g X s ×ₘ (Obj.homO g X t ×ₘ Obj.homO g X r)) ≫ (Obj.homI f σ' s ×ₘ (Obj.homI f σ' t ×ₘ Obj.homI f σ' r)))
      rw [postNat_assocSource, postNat_assocTarget] at h
      simp only [Obj.swap₂_tensor]
      exact h
  | _, _, .assocInv s t r => by
      have h := IsModif.interchange (assocEquiv B).inv
        (Iso.prod (Obj.swap₂ f g s) (Iso.prod (Obj.swap₂ f g t) (Obj.swap₂ f g r)) :
          (Obj.homI f σ s ×ₘ (Obj.homI f σ t ×ₘ Obj.homI f σ r)) ≫ (Obj.homO g X' s ×ₘ (Obj.homO g X' t ×ₘ Obj.homO g X' r)) ≅
            (Obj.homO g X s ×ₘ (Obj.homO g X t ×ₘ Obj.homO g X r)) ≫ (Obj.homI f σ' s ×ₘ (Obj.homI f σ' t ×ₘ Obj.homI f σ' r)))
      rw [postNat_assocTarget, postNat_assocSource] at h
      simp only [Obj.swap₂_tensor]
      exact h
  | _, _, .braid s t => by
      have h := IsModif.interchange (braidEquiv B).hom
        (Iso.prod (Obj.swap₂ f g s) (Obj.swap₂ f g t) :
          (Obj.homI f σ s ×ₘ Obj.homI f σ t) ≫ (Obj.homO g X' s ×ₘ Obj.homO g X' t) ≅
            (Obj.homO g X s ×ₘ Obj.homO g X t) ≫ (Obj.homI f σ' s ×ₘ Obj.homI f σ' t))
      rw [postNat_braidTarget] at h
      simp only [Obj.swap₂_tensor]
      exact h
  | _, _, .comp a b => IsModif.compNatPaste (transport₂_hex f g a) (transport₂_hex f g b)
  | _, _, .whiskerL p a => by
      rename_i s t
      have h₁₂ := IsModif.prod (transport₂_hex_id f g p) (transport₂_hex f g a)
      rw [← compNat_prod, ← compNat_prod] at h₁₂
      have h₁₂' := h₁₂.congr_cell
        (ψ := (Iso.prod (ρ_ (Obj.homO g X' p) ≪≫ (λ_ (Obj.homO g X' p)).symm) (Word.transportO g X' a)).hom)
        (ψ' := (Iso.prod (ρ_ (Obj.homO g X p) ≪≫ (λ_ (Obj.homO g X p)).symm) (Word.transportO g X a)).hom) rfl rfl
      have h := IsModif.postNatSq (tensorFun B) h₁₂'
      simp only [Obj.swap₂_tensor]
      exact h
  | _, _, .whiskerR a q => by
      rename_i s t
      have h₁₂ := IsModif.prod (transport₂_hex f g a) (transport₂_hex_id f g q)
      rw [← compNat_prod, ← compNat_prod] at h₁₂
      have h₁₂' := h₁₂.congr_cell
        (ψ := (Iso.prod (Word.transportO g X' a) (ρ_ (Obj.homO g X' q) ≪≫ (λ_ (Obj.homO g X' q)).symm)).hom)
        (ψ' := (Iso.prod (Word.transportO g X a) (ρ_ (Obj.homO g X q) ≪≫ (λ_ (Obj.homO g X q)).symm)).hom) rfl rfl
      have h := IsModif.postNatSq (tensorFun B) h₁₂'
      simp only [Obj.swap₂_tensor]
      exact h

/-- `Obj.swap₂` at the outer hole is the unit swap of the two stackings' unit constraints. -/
theorem Obj.swap₂_atom_none {X X' : B} {σ σ' : Obj B} (f : X ⟶ X') (g : σ.eval ⟶ σ'.eval) :
    Obj.swap₂ f g (.atom none) =
      (unitSwapIso σ.idHomIso σ'.idHomIso g :
        Obj.homI f σ (.atom none) ≫ Obj.homO g X' (.atom none) ≅ Obj.homO g X (.atom none) ≫ Obj.homI f σ' (.atom none)) := by
  show whiskerRightIso σ.idHomIso g ≪≫ (λ_ g ≪≫ (ρ_ g).symm) ≪≫ whiskerLeftIso g σ'.idHomIso.symm = _
  rw [Iso.trans_assoc]; rfl

/-- `Obj.swap₂` at the inner hole is `idNat f`. -/
theorem Obj.swap₂_atom_some_none {X X' : B} {σ σ' : Obj B} (f : X ⟶ X') (g : σ.eval ⟶ σ'.eval) :
    Obj.swap₂ f g (.atom (some none)) = idNat f := rfl

/-- `Obj.swap₂` under a strand tensored in front: `tlComp₂₂`. -/
theorem Obj.swap₂_tensor_atom_some_some {X X' : B} {σ σ' : Obj B} (f : X ⟶ X') (g : σ.eval ⟶ σ'.eval) (Y : B)
    (t : Obj (Option (Option B))) :
    Obj.swap₂ f g (.tensor (.atom (some (some Y))) t) = tlComp₂₂ Y (Obj.swap₂ f g t) := rfl

/-- `Obj.swap₂` with the inner hole tensored in front: `⊗` on the pair `(idNat f, swap₂ t)`. -/
theorem Obj.swap₂_tensor_atom_some_none {X X' : B} {σ σ' : Obj B} (f : X ⟶ X') (g : σ.eval ⟶ σ'.eval)
    (t : Obj (Option (Option B))) :
    Obj.swap₂ f g (.tensor (.atom (some none)) t) = postNat (tensorFun B) (Iso.prod (idNat f) (Obj.swap₂ f g t)) :=
  rfl

/-- The unit constraint of a stacking with an atom in front is the nested one. -/
theorem Obj.idHomIso_tensor_atom (Y : B) (t : Obj B) :
    (Obj.tensor (.atom Y) t).idHomIso =
      (tlWhisk Y t.idHomIso ≪≫ (tensorFun B).mapId (Y, t.eval) :
        (Obj.tensor (.atom Y) t).idHom ≅ 𝟙 (Obj.tensor (.atom Y) t).eval) := rfl

/-- **The merge of a stacking's identities, in the shape G4's generator writes it**: `𝟙 (Y ⊗ rest) ≅ 𝟙 Y ⊗ₘ …` is
`(mapId (Y, rest)).symm` followed by the merge of the rest under `𝟙 Y ⊗ −`, and a stacking of two atoms is
merged by `(mapId (Y, Z)).symm` alone. -/
noncomputable def Obj.idMerge : ∀ σ : Obj B, 𝟙 σ.eval ≅ σ.idHom
  | .atom _ => Iso.refl _
  | .tensor (.atom Y) (.atom Z) => ((tensorFun B).mapId (Y, Z)).symm
  | .tensor (.atom Y) (.tensor t₁ t₂) =>
      ((tensorFun B).mapId (Y, (Obj.tensor t₁ t₂).eval)).symm ≪≫ tlWhisk Y (Obj.idMerge (.tensor t₁ t₂))
  | .tensor (.tensor s₁ s₂) t =>
      ((tensorFun B).mapId ((Obj.tensor s₁ s₂).eval, t.eval)).symm ≪≫
        (tensorFun B).map₂Iso (Iso.prod (Obj.idMerge (.tensor s₁ s₂)) (Obj.idMerge t) :
          (𝟙 (Obj.tensor s₁ s₂).eval ×ₘ 𝟙 t.eval) ≅ ((Obj.tensor s₁ s₂).idHom ×ₘ t.idHom))

/-- `⊗` on a pair of inverses is the inverse of `⊗` on the pair. -/
theorem map₂Iso_prod_symm_symm {X X' Y Y' : B} {f g : X ⟶ X'} (a : f ≅ g) {k l : Y ⟶ Y'} (b : k ≅ l) :
    (tensorFun B).map₂Iso (Iso.prod a.symm b.symm : (g ×ₘ l) ≅ (f ×ₘ k)) =
      ((tensorFun B).map₂Iso (Iso.prod a b : (f ×ₘ k) ≅ (g ×ₘ l))).symm :=
  Iso.ext rfl

/-- The merge is the inverse of the unit constraint. -/
theorem Obj.idMerge_eq : ∀ σ : Obj B, σ.idMerge = σ.idHomIso.symm
  | .atom _ => rfl
  | .tensor (.atom Y) (.atom Z) => by
      show ((tensorFun B).mapId (Y, Z)).symm = (tlWhisk Y (Iso.refl (𝟙 Z)) ≪≫ (tensorFun B).mapId (Y, Z)).symm
      rw [tlWhisk_refl, Iso.refl_trans]
  | .tensor (.atom Y) (.tensor t₁ t₂) => by
      rw [Obj.idMerge, Obj.idMerge_eq (.tensor t₁ t₂)]
      show ((tensorFun B).mapId (Y, (Obj.tensor t₁ t₂).eval)).symm ≪≫ tlWhisk Y (Obj.tensor t₁ t₂).idHomIso.symm =
        (tlWhisk Y (Obj.tensor t₁ t₂).idHomIso ≪≫ (tensorFun B).mapId (Y, (Obj.tensor t₁ t₂).eval)).symm
      rw [Iso.trans_symm, ← tlWhisk_symm]
  | .tensor (.tensor s₁ s₂) t => by
      rw [Obj.idMerge, Obj.idMerge_eq (.tensor s₁ s₂), Obj.idMerge_eq t, map₂Iso_prod_symm_symm]
      show _ = ((tensorFun B).map₂Iso (Iso.prod (Obj.tensor s₁ s₂).idHomIso t.idHomIso) ≪≫
        (tensorFun B).mapId ((Obj.tensor s₁ s₂).eval, t.eval)).symm
      rw [Iso.trans_symm]; rfl

/-! ### Tails and crossings: the shapes of G4's interchange cells

A *box tail* is a list of strands followed by the outer hole; a *box crossing* is the inner hole (the box's strand) followed by a
tail, under a list of front strands. On these shapes `Obj.swap₂` is G4's cell `tlComp₂₂ … (blockInterchange f (𝟙 … ⊗ₘ g))`
conjugated by G4's merges of the box's unit strands, for a box `f : X ⟶ X`. -/

/-- A tail: strands, then the outer hole. -/
inductive BoxTail (B : Type u) where
  | hole : BoxTail B
  | strand (Y : B) (t : BoxTail B) : BoxTail B

/-- The object of a tail. -/
def BoxTail.toObj : BoxTail B → Obj (Option (Option B))
  | .hole => .atom none
  | .strand Y t => .tensor (.atom (some (some Y))) t.toObj

/-- The unit constraint of the inner mover's identities on a tail. -/
noncomputable def BoxTail.unit {X : B} (f : X ⟶ X) (σ : Obj B) :
    ∀ t : BoxTail B, Obj.homI f σ t.toObj ≅ 𝟙 ((t.toObj.fill₂ X σ).eval)
  | .hole => σ.idHomIso
  | .strand Y t => tlWhisk Y (BoxTail.unit f σ t) ≪≫ (tensorFun B).mapId (Y, (t.toObj.fill₂ X σ).eval)

/-- G4's merge of the identities on a tail: `(mapId).symm` then the merge of the rest under `𝟙 Y ⊗ −`. -/
noncomputable def BoxTail.merge {X : B} (f : X ⟶ X) (σ : Obj B) :
    ∀ t : BoxTail B, 𝟙 ((t.toObj.fill₂ X σ).eval) ≅ Obj.homI f σ t.toObj
  | .hole => σ.idMerge
  | .strand Y t => ((tensorFun B).mapId (Y, (t.toObj.fill₂ X σ).eval)).symm ≪≫ tlWhisk Y (BoxTail.merge f σ t)

/-- The merge is the inverse of the unit constraint. -/
theorem BoxTail.merge_eq {X : B} (f : X ⟶ X) (σ : Obj B) : ∀ t : BoxTail B, BoxTail.merge f σ t = (BoxTail.unit f σ t).symm
  | .hole => Obj.idMerge_eq σ
  | .strand Y t => by
      rw [BoxTail.merge, BoxTail.merge_eq f σ t]
      show _ = (tlWhisk Y (BoxTail.unit f σ t) ≪≫ (tensorFun B).mapId (Y, (t.toObj.fill₂ X σ).eval)).symm
      rw [Iso.trans_symm, ← tlWhisk_symm]; rfl

/-- **`Obj.swap₂` on a tail is the unit swap** of the inner mover's identities past the outer mover. -/
theorem BoxTail.swap₂_eq {X : B} {σ σ' : Obj B} (f : X ⟶ X) (g : σ.eval ⟶ σ'.eval) :
    ∀ t : BoxTail B, Obj.swap₂ f g t.toObj = unitSwapIso (BoxTail.unit f σ t) (BoxTail.unit f σ' t) (Obj.homO g X t.toObj)
  | .hole => Obj.swap₂_atom_none f g
  | .strand Y t => by
      dsimp only [BoxTail.toObj]
      rw [Obj.swap₂_tensor_atom_some_some, BoxTail.swap₂_eq f g t, tlComp₂₂_unitSwapIso]; rfl

/-- A crossing: the box's strand, then a tail, under front strands. -/
inductive BoxCross (B : Type u) where
  | box (t : BoxTail B) : BoxCross B
  | front (Y : B) (c : BoxCross B) : BoxCross B

/-- The object of a crossing. -/
def BoxCross.toObj : BoxCross B → Obj (Option (Option B))
  | .box t => .tensor (.atom (some none)) t.toObj
  | .front Y c => .tensor (.atom (some (some Y))) c.toObj

/-- The box's mover with a single identity on the tail, G4's form `𝟙 Y₁ ⊗ₘ (… ⊗ₘ (f ⊗ₘ 𝟙 (tail)))`. -/
def BoxCross.single {X : B} (f : X ⟶ X) (σ : Obj B) : ∀ c : BoxCross B, (c.toObj.fill₂ X σ).eval ⟶ (c.toObj.fill₂ X σ).eval
  | .box t => f ⊗ₘ 𝟙 ((t.toObj.fill₂ X σ).eval)
  | .front Y c => 𝟙 Y ⊗ₘ BoxCross.single f σ c

/-- G4's merge from the single-identity mover to the strand-wise one. -/
noncomputable def BoxCross.merge {X : B} (f : X ⟶ X) (σ : Obj B) :
    ∀ c : BoxCross B, BoxCross.single f σ c ≅ Obj.homI f σ c.toObj
  | .box t => (tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (BoxTail.merge f σ t))
  | .front Y c => tlWhisk Y (BoxCross.merge f σ c)

/-- G4's interchange cell of the box with the outer mover: `blockInterchange` under `tlComp₂₂`. -/
noncomputable def BoxCross.cell {X : B} {σ σ' : Obj B} (f : X ⟶ X) (g : σ.eval ⟶ σ'.eval) :
    ∀ c : BoxCross B, Obj.homO g X c.toObj ≫ BoxCross.single f σ' c ≅ BoxCross.single f σ c ≫ Obj.homO g X c.toObj
  | .box t => blockInterchange f (Obj.homO g X t.toObj)
  | .front Y c => tlComp₂₂ Y (BoxCross.cell f g c)

/-- **`Obj.swap₂` on a crossing is G4's interchange cell conjugated by G4's merges.** -/
theorem BoxCross.swap₂_eq {X : B} {σ σ' : Obj B} (f : X ⟶ X) (g : σ.eval ⟶ σ'.eval) :
    ∀ c : BoxCross B, Obj.swap₂ f g c.toObj =
      whiskerRightIso (BoxCross.merge f σ c).symm (Obj.homO g X c.toObj) ≪≫ (BoxCross.cell f g c).symm ≪≫
        whiskerLeftIso (Obj.homO g X c.toObj) (BoxCross.merge f σ' c)
  | .box t => by
      show postNat (tensorFun B) (Iso.prod (idNat f) (Obj.swap₂ f g t.toObj)) =
        whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (BoxTail.merge f σ t))).symm
            (𝟙 X ⊗ₘ Obj.homO g X t.toObj) ≪≫
          (blockInterchange f (Obj.homO g X t.toObj)).symm ≪≫
          whiskerLeftIso (𝟙 X ⊗ₘ Obj.homO g X t.toObj) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl f) (BoxTail.merge f σ' t)))
      rw [BoxTail.swap₂_eq, postNat_idNat_unitSwapIso, BoxTail.merge_eq, BoxTail.merge_eq, map₂Iso_prod_refl_symm,
        map₂Iso_prod_refl_symm, Iso.symm_symm_eq]
  | .front Y c => by
      show tlComp₂₂ Y (Obj.swap₂ f g c.toObj) =
        whiskerRightIso (tlWhisk Y (BoxCross.merge f σ c)).symm (𝟙 Y ⊗ₘ Obj.homO g X c.toObj) ≪≫
          (tlComp₂₂ Y (BoxCross.cell f g c)).symm ≪≫
          whiskerLeftIso (𝟙 Y ⊗ₘ Obj.homO g X c.toObj) (tlWhisk Y (BoxCross.merge f σ' c))
      rw [BoxCross.swap₂_eq f g c, ← Iso.symm_symm_eq (BoxCross.merge f σ' c), tlComp₂₂_conj, ← tlComp₂₂_symm,
        ← tlWhisk_symm, ← tlWhisk_symm, Iso.symm_symm_eq]

/-- **G4's interchange cell is `Obj.swap₂` conjugated by the merges**: the form of the Step-D bridges. -/
theorem BoxCross.cell_symm_eq {X : B} {σ σ' : Obj B} (f : X ⟶ X) (g : σ.eval ⟶ σ'.eval) (c : BoxCross B) :
    (BoxCross.cell f g c).symm =
      whiskerRightIso (BoxCross.merge f σ c) (Obj.homO g X c.toObj) ≪≫ Obj.swap₂ f g c.toObj ≪≫
        whiskerLeftIso (Obj.homO g X c.toObj) (BoxCross.merge f σ' c).symm := by
  rw [BoxCross.swap₂_eq]
  simp only [Iso.trans_assoc, whiskerRightIso_trans_assoc, Iso.self_symm_id, whiskerRightIso_refl', Iso.refl_trans,
    ← whiskerLeftIso_trans', whiskerLeftIso_refl', Iso.trans_refl]

/-- **The hexagon's first square in the walk's cells**: the pasting of G4's interchange cell `(BoxCross.cell f g c₁).symm`
with the inverse of a carry cell `whiskerLeftIso _ M₂ ≪≫ N.symm ≪≫ whiskerRightIso M₁.symm _` (the transport `N` of the
strand-wise box, merged on both ends) is the pasting of `Obj.swap₂` with `N`, conjugated by the outer merges. -/
theorem BoxCross.compNat_carry {X : B} {σ σ' : Obj B} (f : X ⟶ X) (g : σ.eval ⟶ σ'.eval) (c₁ c₂ : BoxCross B)
    {b b' : (c₁.toObj.fill₂ X σ').eval ⟶ (c₂.toObj.fill₂ X σ').eval}
    (N : Obj.homI f σ' c₁.toObj ≫ b ≅ b' ≫ Obj.homI f σ' c₂.toObj) :
    compNat (BoxCross.cell f g c₁).symm
        (whiskerLeftIso b' (BoxCross.merge f σ' c₂) ≪≫ N.symm ≪≫ whiskerRightIso (BoxCross.merge f σ' c₁).symm b).symm =
      (whiskerRightIso (BoxCross.merge f σ c₁) (Obj.homO g X c₁.toObj ≫ b) ≪≫ compNat (Obj.swap₂ f g c₁.toObj) N) ≪≫
        whiskerLeftIso (Obj.homO g X c₁.toObj ≫ b') (BoxCross.merge f σ' c₂).symm := by
  rw [BoxCross.cell_symm_eq]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_symm'', whiskerRightIso_symm'', Iso.trans_assoc]
  rw [compNat_conj_first, compNat_cancel_mid, compNat_conj_last]

/-- **The hexagon's second square in the walk's cells**: the pasting of the inverse of a carry cell with G4's interchange
cell `(BoxCross.cell f g c₂).symm` is the pasting of `N` with `Obj.swap₂`, conjugated by the outer merges. -/
theorem BoxCross.carry_compNat {X : B} {σ σ' : Obj B} (f : X ⟶ X) (g : σ.eval ⟶ σ'.eval) (c₁ c₂ : BoxCross B)
    {a a' : (c₁.toObj.fill₂ X σ).eval ⟶ (c₂.toObj.fill₂ X σ).eval}
    (N : Obj.homI f σ c₁.toObj ≫ a ≅ a' ≫ Obj.homI f σ c₂.toObj) :
    compNat (whiskerLeftIso a' (BoxCross.merge f σ c₂) ≪≫ N.symm ≪≫ whiskerRightIso (BoxCross.merge f σ c₁).symm a).symm
        (BoxCross.cell f g c₂).symm =
      (whiskerRightIso (BoxCross.merge f σ c₁) (a ≫ Obj.homO g X c₂.toObj) ≪≫ compNat N (Obj.swap₂ f g c₂.toObj)) ≪≫
        whiskerLeftIso (a' ≫ Obj.homO g X c₂.toObj) (BoxCross.merge f σ' c₂).symm := by
  rw [BoxCross.cell_symm_eq]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_symm'', whiskerRightIso_symm'', Iso.trans_assoc]
  rw [compNat_conj_first, compNat_cancel_mid, compNat_conj_last]

end Cattrace.BraidedMonoidalBicategory
