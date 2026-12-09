import Cattrace.Bicategory.Monoidal.SlotUnitForms.CrossHex
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest

/-!
# Walk normal forms: the far commutation and the swap block under `n` whiskers

The walk blocks of the right identity (side A, stage (1): `g1eRASq1Blk14`, `g1eRASq3Blk47`, `g1eRASq4Blk169`) are two
sequences of cells — a source passing an event (`srcBottomPast` under `tlComp₂₂` levels), two events swapping — that
differ by far commutations (a cell and a cell two or more positions deeper commute: `front_cell_comm`) and by swap blocks
(a source passing two events and their swap: `swap_rest_of` of `srcBottomPast_swap`). Their bodies normalise both sides to
the distributed form of `simp only [whiskerLeft_comp, Category.assoc]`, where every cell is a run of three factors under
the whiskers of its depth, and then carry out a planned sequence of far commutations (`rw`, three factors each) and swap
blocks (`rw [← swap_rest_of_w…]`); this part has the two lemmas in that form under `0`–`7` whiskers, with a trailing factor
`h` so that they rewrite inside a chain (`rw` cannot match a pattern that ends at the end of a right-nested chain):

* `front_cell_comm₂`: `front_cell_comm` for a 2-cell `γ` (not only an isomorphism's `hom`);
* `front_cell_comm_w0` … `front_cell_comm_w7`: the far commutation under `n` whiskers, deeper cell first on the right;
* `swap_rest_of_w0` … `swap_rest_of_w7`: `swap_rest_of` under `n` whiskers;
* `front_cell_comm_w<n>_r<m>` (`n = 0..7`, `m = 3, 6, 9, 12, 15`): the far commutation of a cell with a run of `m` deeper factors
  (`m / 3` cells) in one rewrite;
* v3: `IsModif.toH`, `IsModif.toH'`, `swap_rest_of_inv`, `swap_rest_of_inv_w<n>`, `split_rest_of_inv_w<n>`: the inverse-pass variants of the
  swap and split blocks (a mover passing a letter backwards), for the walk blocks of the right identity.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic

variable {C : Type u} [Bicategory.{w, v} C]

/-- `front_cell_comm` for a 2-cell: a cell `γ` on `a ⊙ b` and a cell `θ` two positions deeper commute. -/
theorem front_cell_comm₂ {P Q R S U : C} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R} (γ : a ≫ b ⟶ a' ≫ b')
    {t t' : R ⟶ U} (θ : t ⟶ t') :
    (α_ a b t).inv ≫ γ ▷ t ≫ (α_ a' b' t).hom ≫ a' ◁ (b' ◁ θ) =
      a ◁ (b ◁ θ) ≫ (α_ a b t').inv ≫ γ ▷ t' ≫ (α_ a' b' t').hom := by
  rw [← associator_naturality_right, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]

/-- The far commutation under `0` whiskers, the deeper cell first on the right. -/
theorem front_cell_comm_w0 {P Q R S U : C} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t t' : R ⟶ U} (θ : t ⟶ t') {v : P ⟶ U} (h : a' ≫ b' ≫ t' ⟶ v) :
    (α_ a b t).inv ≫ γ ▷ t ≫ (α_ a' b' t).hom ≫ a' ◁ (b' ◁ θ) ≫ h =
      a ◁ (b ◁ θ) ≫ (α_ a b t').inv ≫ γ ▷ t' ≫ (α_ a' b' t').hom ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => z ≫ h) (front_cell_comm₂ γ θ)

/-- The far commutation under `1` whisker, the deeper cell first on the right. -/
theorem front_cell_comm_w1 {Z₁ P Q R S U : C} (f₁ : Z₁ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t t' : R ⟶ U} (θ : t ⟶ t') {v : Z₁ ⟶ U} (h : f₁ ≫ a' ≫ b' ≫ t' ⟶ v) :
    f₁ ◁ ((α_ a b t).inv) ≫ f₁ ◁ (γ ▷ t) ≫ f₁ ◁ ((α_ a' b' t).hom) ≫ f₁ ◁ (a' ◁ (b' ◁ θ)) ≫ h =
      f₁ ◁ (a ◁ (b ◁ θ)) ≫ f₁ ◁ ((α_ a b t').inv) ≫ f₁ ◁ (γ ▷ t') ≫ f₁ ◁ ((α_ a' b' t').hom) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (z) ≫ h) (front_cell_comm₂ γ θ)

/-- The far commutation under `2` whiskers, the deeper cell first on the right. -/
theorem front_cell_comm_w2 {Z₁ Z₂ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t t' : R ⟶ U} (θ : t ⟶ t') {v : Z₁ ⟶ U} (h : f₁ ≫ f₂ ≫ a' ≫ b' ≫ t' ⟶ v) :
    f₁ ◁ (f₂ ◁ ((α_ a b t).inv)) ≫ f₁ ◁ (f₂ ◁ (γ ▷ t)) ≫ f₁ ◁ (f₂ ◁ ((α_ a' b' t).hom)) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ))) ≫ h =
      f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ))) ≫ f₁ ◁ (f₂ ◁ ((α_ a b t').inv)) ≫ f₁ ◁ (f₂ ◁ (γ ▷ t')) ≫ f₁ ◁ (f₂ ◁ ((α_ a' b' t').hom)) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (z)) ≫ h) (front_cell_comm₂ γ θ)

/-- The far commutation under `3` whiskers, the deeper cell first on the right. -/
theorem front_cell_comm_w3 {Z₁ Z₂ Z₃ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t t' : R ⟶ U} (θ : t ⟶ t') {v : Z₁ ⟶ U} (h : f₁ ≫ f₂ ≫ f₃ ≫ a' ≫ b' ≫ t' ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a b t).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (γ ▷ t))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a' b' t).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ)))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a b t').inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (γ ▷ t'))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a' b' t').hom))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (z))) ≫ h) (front_cell_comm₂ γ θ)

/-- The far commutation under `4` whiskers, the deeper cell first on the right. -/
theorem front_cell_comm_w4 {Z₁ Z₂ Z₃ Z₄ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t t' : R ⟶ U} (θ : t ⟶ t') {v : Z₁ ⟶ U} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ a' ≫ b' ≫ t' ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a b t).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (γ ▷ t)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a' b' t).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a b t').inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (γ ▷ t')))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a' b' t').hom)))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (z)))) ≫ h) (front_cell_comm₂ γ θ)

/-- The far commutation under `5` whiskers, the deeper cell first on the right. -/
theorem front_cell_comm_w5 {Z₁ Z₂ Z₃ Z₄ Z₅ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t t' : R ⟶ U} (θ : t ⟶ t') {v : Z₁ ⟶ U} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ a' ≫ b' ≫ t' ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a b t).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (γ ▷ t))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a' b' t).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ)))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a b t').inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (γ ▷ t'))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a' b' t').hom))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (z))))) ≫ h) (front_cell_comm₂ γ θ)

/-- The far commutation under `6` whiskers, the deeper cell first on the right. -/
theorem front_cell_comm_w6 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t t' : R ⟶ U} (θ : t ⟶ t') {v : Z₁ ⟶ U} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ a' ≫ b' ≫ t' ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a b t).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (γ ▷ t)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a' b' t).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a b t').inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (γ ▷ t')))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a' b' t').hom)))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (z)))))) ≫ h) (front_cell_comm₂ γ θ)

/-- The far commutation under `7` whiskers, the deeper cell first on the right. -/
theorem front_cell_comm_w7 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ Z₇) (f₇ : Z₇ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t t' : R ⟶ U} (θ : t ⟶ t') {v : Z₁ ⟶ U} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ ≫ a' ≫ b' ≫ t' ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a b t).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (γ ▷ t))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a' b' t).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ)))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a b t').inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (γ ▷ t'))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a' b' t').hom))))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (z))))))) ≫ h) (front_cell_comm₂ γ θ)

/-! ### A cell passing a run of deeper factors

A cell at depth `s` commutes with a whole run of `m` factors at depth `≥ s + 2` in one rewrite (`m = 3k` for `k` cells of three
factors): `front_cell_comm_w<s>_r<m>`, run first on the right. -/

/-- The far commutation of a cell with a run of `3` deeper factors under `0` whiskers, the run first on the right. -/
theorem front_cell_comm_w0_r3 {P Q R S U : C} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) {v : P ⟶ U}
    (h : a' ≫ b' ≫ t₃ ⟶ v) :
    (α_ a b t₀).inv ≫ γ ▷ t₀ ≫ (α_ a' b' t₀).hom ≫ a' ◁ (b' ◁ θ₁) ≫ a' ◁ (b' ◁ θ₂) ≫ a' ◁ (b' ◁ θ₃) ≫ h =
      a ◁ (b ◁ θ₁) ≫ a ◁ (b ◁ θ₂) ≫ a ◁ (b ◁ θ₃) ≫ (α_ a b t₃).inv ≫ γ ▷ t₃ ≫ (α_ a' b' t₃).hom ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => z ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃))

/-- The far commutation of a cell with a run of `6` deeper factors under `0` whiskers, the run first on the right. -/
theorem front_cell_comm_w0_r6 {P Q R S U : C} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) {v : P ⟶ U}
    (h : a' ≫ b' ≫ t₆ ⟶ v) :
    (α_ a b t₀).inv ≫ γ ▷ t₀ ≫ (α_ a' b' t₀).hom ≫ a' ◁ (b' ◁ θ₁) ≫ a' ◁ (b' ◁ θ₂) ≫ a' ◁ (b' ◁ θ₃) ≫ a' ◁ (b' ◁ θ₄) ≫ a' ◁ (b' ◁ θ₅) ≫ a' ◁ (b' ◁ θ₆) ≫ h =
      a ◁ (b ◁ θ₁) ≫ a ◁ (b ◁ θ₂) ≫ a ◁ (b ◁ θ₃) ≫ a ◁ (b ◁ θ₄) ≫ a ◁ (b ◁ θ₅) ≫ a ◁ (b ◁ θ₆) ≫ (α_ a b t₆).inv ≫ γ ▷ t₆ ≫ (α_ a' b' t₆).hom ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => z ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆))

/-- The far commutation of a cell with a run of `9` deeper factors under `0` whiskers, the run first on the right. -/
theorem front_cell_comm_w0_r9 {P Q R S U : C} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) {v : P ⟶ U}
    (h : a' ≫ b' ≫ t₉ ⟶ v) :
    (α_ a b t₀).inv ≫ γ ▷ t₀ ≫ (α_ a' b' t₀).hom ≫ a' ◁ (b' ◁ θ₁) ≫ a' ◁ (b' ◁ θ₂) ≫ a' ◁ (b' ◁ θ₃) ≫ a' ◁ (b' ◁ θ₄) ≫ a' ◁ (b' ◁ θ₅) ≫ a' ◁ (b' ◁ θ₆) ≫ a' ◁ (b' ◁ θ₇) ≫ a' ◁ (b' ◁ θ₈) ≫ a' ◁ (b' ◁ θ₉) ≫ h =
      a ◁ (b ◁ θ₁) ≫ a ◁ (b ◁ θ₂) ≫ a ◁ (b ◁ θ₃) ≫ a ◁ (b ◁ θ₄) ≫ a ◁ (b ◁ θ₅) ≫ a ◁ (b ◁ θ₆) ≫ a ◁ (b ◁ θ₇) ≫ a ◁ (b ◁ θ₈) ≫ a ◁ (b ◁ θ₉) ≫ (α_ a b t₉).inv ≫ γ ▷ t₉ ≫ (α_ a' b' t₉).hom ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => z ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉))

/-- The far commutation of a cell with a run of `12` deeper factors under `0` whiskers, the run first on the right. -/
theorem front_cell_comm_w0_r12 {P Q R S U : C} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) {v : P ⟶ U}
    (h : a' ≫ b' ≫ t₁₂ ⟶ v) :
    (α_ a b t₀).inv ≫ γ ▷ t₀ ≫ (α_ a' b' t₀).hom ≫ a' ◁ (b' ◁ θ₁) ≫ a' ◁ (b' ◁ θ₂) ≫ a' ◁ (b' ◁ θ₃) ≫ a' ◁ (b' ◁ θ₄) ≫ a' ◁ (b' ◁ θ₅) ≫ a' ◁ (b' ◁ θ₆) ≫ a' ◁ (b' ◁ θ₇) ≫ a' ◁ (b' ◁ θ₈) ≫ a' ◁ (b' ◁ θ₉) ≫ a' ◁ (b' ◁ θ₁₀) ≫ a' ◁ (b' ◁ θ₁₁) ≫ a' ◁ (b' ◁ θ₁₂) ≫ h =
      a ◁ (b ◁ θ₁) ≫ a ◁ (b ◁ θ₂) ≫ a ◁ (b ◁ θ₃) ≫ a ◁ (b ◁ θ₄) ≫ a ◁ (b ◁ θ₅) ≫ a ◁ (b ◁ θ₆) ≫ a ◁ (b ◁ θ₇) ≫ a ◁ (b ◁ θ₈) ≫ a ◁ (b ◁ θ₉) ≫ a ◁ (b ◁ θ₁₀) ≫ a ◁ (b ◁ θ₁₁) ≫ a ◁ (b ◁ θ₁₂) ≫ (α_ a b t₁₂).inv ≫ γ ▷ t₁₂ ≫ (α_ a' b' t₁₂).hom ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => z ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂))

/-- The far commutation of a cell with a run of `15` deeper factors under `0` whiskers, the run first on the right. -/
theorem front_cell_comm_w0_r15 {P Q R S U : C} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ t₁₃ t₁₄ t₁₅ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) (θ₁₃ : t₁₂ ⟶ t₁₃) (θ₁₄ : t₁₃ ⟶ t₁₄) (θ₁₅ : t₁₄ ⟶ t₁₅) {v : P ⟶ U}
    (h : a' ≫ b' ≫ t₁₅ ⟶ v) :
    (α_ a b t₀).inv ≫ γ ▷ t₀ ≫ (α_ a' b' t₀).hom ≫ a' ◁ (b' ◁ θ₁) ≫ a' ◁ (b' ◁ θ₂) ≫ a' ◁ (b' ◁ θ₃) ≫ a' ◁ (b' ◁ θ₄) ≫ a' ◁ (b' ◁ θ₅) ≫ a' ◁ (b' ◁ θ₆) ≫ a' ◁ (b' ◁ θ₇) ≫ a' ◁ (b' ◁ θ₈) ≫ a' ◁ (b' ◁ θ₉) ≫ a' ◁ (b' ◁ θ₁₀) ≫ a' ◁ (b' ◁ θ₁₁) ≫ a' ◁ (b' ◁ θ₁₂) ≫ a' ◁ (b' ◁ θ₁₃) ≫ a' ◁ (b' ◁ θ₁₄) ≫ a' ◁ (b' ◁ θ₁₅) ≫ h =
      a ◁ (b ◁ θ₁) ≫ a ◁ (b ◁ θ₂) ≫ a ◁ (b ◁ θ₃) ≫ a ◁ (b ◁ θ₄) ≫ a ◁ (b ◁ θ₅) ≫ a ◁ (b ◁ θ₆) ≫ a ◁ (b ◁ θ₇) ≫ a ◁ (b ◁ θ₈) ≫ a ◁ (b ◁ θ₉) ≫ a ◁ (b ◁ θ₁₀) ≫ a ◁ (b ◁ θ₁₁) ≫ a ◁ (b ◁ θ₁₂) ≫ a ◁ (b ◁ θ₁₃) ≫ a ◁ (b ◁ θ₁₄) ≫ a ◁ (b ◁ θ₁₅) ≫ (α_ a b t₁₅).inv ≫ γ ▷ t₁₅ ≫ (α_ a' b' t₁₅).hom ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => z ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂ ≫ θ₁₃ ≫ θ₁₄ ≫ θ₁₅))

/-- The far commutation of a cell with a run of `3` deeper factors under `1` whiskers, the run first on the right. -/
theorem front_cell_comm_w1_r3 {Z₁ P Q R S U : C} (f₁ : Z₁ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) {v : Z₁ ⟶ U}
    (h : f₁ ≫ a' ≫ b' ≫ t₃ ⟶ v) :
    f₁ ◁ ((α_ a b t₀).inv) ≫ f₁ ◁ (γ ▷ t₀) ≫ f₁ ◁ ((α_ a' b' t₀).hom) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₂)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₃)) ≫ h =
      f₁ ◁ (a ◁ (b ◁ θ₁)) ≫ f₁ ◁ (a ◁ (b ◁ θ₂)) ≫ f₁ ◁ (a ◁ (b ◁ θ₃)) ≫ f₁ ◁ ((α_ a b t₃).inv) ≫ f₁ ◁ (γ ▷ t₃) ≫ f₁ ◁ ((α_ a' b' t₃).hom) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (z) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃))

/-- The far commutation of a cell with a run of `6` deeper factors under `1` whiskers, the run first on the right. -/
theorem front_cell_comm_w1_r6 {Z₁ P Q R S U : C} (f₁ : Z₁ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) {v : Z₁ ⟶ U}
    (h : f₁ ≫ a' ≫ b' ≫ t₆ ⟶ v) :
    f₁ ◁ ((α_ a b t₀).inv) ≫ f₁ ◁ (γ ▷ t₀) ≫ f₁ ◁ ((α_ a' b' t₀).hom) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₂)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₃)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₄)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₅)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₆)) ≫ h =
      f₁ ◁ (a ◁ (b ◁ θ₁)) ≫ f₁ ◁ (a ◁ (b ◁ θ₂)) ≫ f₁ ◁ (a ◁ (b ◁ θ₃)) ≫ f₁ ◁ (a ◁ (b ◁ θ₄)) ≫ f₁ ◁ (a ◁ (b ◁ θ₅)) ≫ f₁ ◁ (a ◁ (b ◁ θ₆)) ≫ f₁ ◁ ((α_ a b t₆).inv) ≫ f₁ ◁ (γ ▷ t₆) ≫ f₁ ◁ ((α_ a' b' t₆).hom) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (z) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆))

/-- The far commutation of a cell with a run of `9` deeper factors under `1` whiskers, the run first on the right. -/
theorem front_cell_comm_w1_r9 {Z₁ P Q R S U : C} (f₁ : Z₁ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) {v : Z₁ ⟶ U}
    (h : f₁ ≫ a' ≫ b' ≫ t₉ ⟶ v) :
    f₁ ◁ ((α_ a b t₀).inv) ≫ f₁ ◁ (γ ▷ t₀) ≫ f₁ ◁ ((α_ a' b' t₀).hom) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₂)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₃)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₄)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₅)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₆)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₇)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₈)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₉)) ≫ h =
      f₁ ◁ (a ◁ (b ◁ θ₁)) ≫ f₁ ◁ (a ◁ (b ◁ θ₂)) ≫ f₁ ◁ (a ◁ (b ◁ θ₃)) ≫ f₁ ◁ (a ◁ (b ◁ θ₄)) ≫ f₁ ◁ (a ◁ (b ◁ θ₅)) ≫ f₁ ◁ (a ◁ (b ◁ θ₆)) ≫ f₁ ◁ (a ◁ (b ◁ θ₇)) ≫ f₁ ◁ (a ◁ (b ◁ θ₈)) ≫ f₁ ◁ (a ◁ (b ◁ θ₉)) ≫ f₁ ◁ ((α_ a b t₉).inv) ≫ f₁ ◁ (γ ▷ t₉) ≫ f₁ ◁ ((α_ a' b' t₉).hom) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (z) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉))

/-- The far commutation of a cell with a run of `12` deeper factors under `1` whiskers, the run first on the right. -/
theorem front_cell_comm_w1_r12 {Z₁ P Q R S U : C} (f₁ : Z₁ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) {v : Z₁ ⟶ U}
    (h : f₁ ≫ a' ≫ b' ≫ t₁₂ ⟶ v) :
    f₁ ◁ ((α_ a b t₀).inv) ≫ f₁ ◁ (γ ▷ t₀) ≫ f₁ ◁ ((α_ a' b' t₀).hom) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₂)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₃)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₄)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₅)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₆)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₇)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₈)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₉)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁₀)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁₁)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁₂)) ≫ h =
      f₁ ◁ (a ◁ (b ◁ θ₁)) ≫ f₁ ◁ (a ◁ (b ◁ θ₂)) ≫ f₁ ◁ (a ◁ (b ◁ θ₃)) ≫ f₁ ◁ (a ◁ (b ◁ θ₄)) ≫ f₁ ◁ (a ◁ (b ◁ θ₅)) ≫ f₁ ◁ (a ◁ (b ◁ θ₆)) ≫ f₁ ◁ (a ◁ (b ◁ θ₇)) ≫ f₁ ◁ (a ◁ (b ◁ θ₈)) ≫ f₁ ◁ (a ◁ (b ◁ θ₉)) ≫ f₁ ◁ (a ◁ (b ◁ θ₁₀)) ≫ f₁ ◁ (a ◁ (b ◁ θ₁₁)) ≫ f₁ ◁ (a ◁ (b ◁ θ₁₂)) ≫ f₁ ◁ ((α_ a b t₁₂).inv) ≫ f₁ ◁ (γ ▷ t₁₂) ≫ f₁ ◁ ((α_ a' b' t₁₂).hom) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (z) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂))

/-- The far commutation of a cell with a run of `15` deeper factors under `1` whiskers, the run first on the right. -/
theorem front_cell_comm_w1_r15 {Z₁ P Q R S U : C} (f₁ : Z₁ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ t₁₃ t₁₄ t₁₅ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) (θ₁₃ : t₁₂ ⟶ t₁₃) (θ₁₄ : t₁₃ ⟶ t₁₄) (θ₁₅ : t₁₄ ⟶ t₁₅) {v : Z₁ ⟶ U}
    (h : f₁ ≫ a' ≫ b' ≫ t₁₅ ⟶ v) :
    f₁ ◁ ((α_ a b t₀).inv) ≫ f₁ ◁ (γ ▷ t₀) ≫ f₁ ◁ ((α_ a' b' t₀).hom) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₂)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₃)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₄)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₅)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₆)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₇)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₈)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₉)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁₀)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁₁)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁₂)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁₃)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁₄)) ≫ f₁ ◁ (a' ◁ (b' ◁ θ₁₅)) ≫ h =
      f₁ ◁ (a ◁ (b ◁ θ₁)) ≫ f₁ ◁ (a ◁ (b ◁ θ₂)) ≫ f₁ ◁ (a ◁ (b ◁ θ₃)) ≫ f₁ ◁ (a ◁ (b ◁ θ₄)) ≫ f₁ ◁ (a ◁ (b ◁ θ₅)) ≫ f₁ ◁ (a ◁ (b ◁ θ₆)) ≫ f₁ ◁ (a ◁ (b ◁ θ₇)) ≫ f₁ ◁ (a ◁ (b ◁ θ₈)) ≫ f₁ ◁ (a ◁ (b ◁ θ₉)) ≫ f₁ ◁ (a ◁ (b ◁ θ₁₀)) ≫ f₁ ◁ (a ◁ (b ◁ θ₁₁)) ≫ f₁ ◁ (a ◁ (b ◁ θ₁₂)) ≫ f₁ ◁ (a ◁ (b ◁ θ₁₃)) ≫ f₁ ◁ (a ◁ (b ◁ θ₁₄)) ≫ f₁ ◁ (a ◁ (b ◁ θ₁₅)) ≫ f₁ ◁ ((α_ a b t₁₅).inv) ≫ f₁ ◁ (γ ▷ t₁₅) ≫ f₁ ◁ ((α_ a' b' t₁₅).hom) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (z) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂ ≫ θ₁₃ ≫ θ₁₄ ≫ θ₁₅))

/-- The far commutation of a cell with a run of `3` deeper factors under `2` whiskers, the run first on the right. -/
theorem front_cell_comm_w2_r3 {Z₁ Z₂ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ a' ≫ b' ≫ t₃ ⟶ v) :
    f₁ ◁ (f₂ ◁ ((α_ a b t₀).inv)) ≫ f₁ ◁ (f₂ ◁ (γ ▷ t₀)) ≫ f₁ ◁ (f₂ ◁ ((α_ a' b' t₀).hom)) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₂))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₃))) ≫ h =
      f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₂))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₃))) ≫ f₁ ◁ (f₂ ◁ ((α_ a b t₃).inv)) ≫ f₁ ◁ (f₂ ◁ (γ ▷ t₃)) ≫ f₁ ◁ (f₂ ◁ ((α_ a' b' t₃).hom)) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (z)) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃))

/-- The far commutation of a cell with a run of `6` deeper factors under `2` whiskers, the run first on the right. -/
theorem front_cell_comm_w2_r6 {Z₁ Z₂ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ a' ≫ b' ≫ t₆ ⟶ v) :
    f₁ ◁ (f₂ ◁ ((α_ a b t₀).inv)) ≫ f₁ ◁ (f₂ ◁ (γ ▷ t₀)) ≫ f₁ ◁ (f₂ ◁ ((α_ a' b' t₀).hom)) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₂))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₃))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₄))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₅))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₆))) ≫ h =
      f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₂))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₃))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₄))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₅))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₆))) ≫ f₁ ◁ (f₂ ◁ ((α_ a b t₆).inv)) ≫ f₁ ◁ (f₂ ◁ (γ ▷ t₆)) ≫ f₁ ◁ (f₂ ◁ ((α_ a' b' t₆).hom)) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (z)) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆))

/-- The far commutation of a cell with a run of `9` deeper factors under `2` whiskers, the run first on the right. -/
theorem front_cell_comm_w2_r9 {Z₁ Z₂ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ a' ≫ b' ≫ t₉ ⟶ v) :
    f₁ ◁ (f₂ ◁ ((α_ a b t₀).inv)) ≫ f₁ ◁ (f₂ ◁ (γ ▷ t₀)) ≫ f₁ ◁ (f₂ ◁ ((α_ a' b' t₀).hom)) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₂))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₃))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₄))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₅))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₆))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₇))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₈))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₉))) ≫ h =
      f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₂))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₃))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₄))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₅))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₆))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₇))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₈))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₉))) ≫ f₁ ◁ (f₂ ◁ ((α_ a b t₉).inv)) ≫ f₁ ◁ (f₂ ◁ (γ ▷ t₉)) ≫ f₁ ◁ (f₂ ◁ ((α_ a' b' t₉).hom)) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (z)) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉))

/-- The far commutation of a cell with a run of `12` deeper factors under `2` whiskers, the run first on the right. -/
theorem front_cell_comm_w2_r12 {Z₁ Z₂ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ a' ≫ b' ≫ t₁₂ ⟶ v) :
    f₁ ◁ (f₂ ◁ ((α_ a b t₀).inv)) ≫ f₁ ◁ (f₂ ◁ (γ ▷ t₀)) ≫ f₁ ◁ (f₂ ◁ ((α_ a' b' t₀).hom)) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₂))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₃))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₄))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₅))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₆))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₇))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₈))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₉))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁₀))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁₁))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁₂))) ≫ h =
      f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₂))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₃))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₄))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₅))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₆))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₇))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₈))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₉))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁₀))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁₁))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁₂))) ≫ f₁ ◁ (f₂ ◁ ((α_ a b t₁₂).inv)) ≫ f₁ ◁ (f₂ ◁ (γ ▷ t₁₂)) ≫ f₁ ◁ (f₂ ◁ ((α_ a' b' t₁₂).hom)) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (z)) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂))

/-- The far commutation of a cell with a run of `15` deeper factors under `2` whiskers, the run first on the right. -/
theorem front_cell_comm_w2_r15 {Z₁ Z₂ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ t₁₃ t₁₄ t₁₅ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) (θ₁₃ : t₁₂ ⟶ t₁₃) (θ₁₄ : t₁₃ ⟶ t₁₄) (θ₁₅ : t₁₄ ⟶ t₁₅) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ a' ≫ b' ≫ t₁₅ ⟶ v) :
    f₁ ◁ (f₂ ◁ ((α_ a b t₀).inv)) ≫ f₁ ◁ (f₂ ◁ (γ ▷ t₀)) ≫ f₁ ◁ (f₂ ◁ ((α_ a' b' t₀).hom)) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₂))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₃))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₄))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₅))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₆))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₇))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₈))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₉))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁₀))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁₁))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁₂))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁₃))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁₄))) ≫ f₁ ◁ (f₂ ◁ (a' ◁ (b' ◁ θ₁₅))) ≫ h =
      f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₂))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₃))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₄))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₅))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₆))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₇))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₈))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₉))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁₀))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁₁))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁₂))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁₃))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁₄))) ≫ f₁ ◁ (f₂ ◁ (a ◁ (b ◁ θ₁₅))) ≫ f₁ ◁ (f₂ ◁ ((α_ a b t₁₅).inv)) ≫ f₁ ◁ (f₂ ◁ (γ ▷ t₁₅)) ≫ f₁ ◁ (f₂ ◁ ((α_ a' b' t₁₅).hom)) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (z)) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂ ≫ θ₁₃ ≫ θ₁₄ ≫ θ₁₅))

/-- The far commutation of a cell with a run of `3` deeper factors under `3` whiskers, the run first on the right. -/
theorem front_cell_comm_w3_r3 {Z₁ Z₂ Z₃ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ a' ≫ b' ≫ t₃ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a b t₀).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (γ ▷ t₀))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a' b' t₀).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₃)))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₃)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a b t₃).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (γ ▷ t₃))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a' b' t₃).hom))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (z))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃))

/-- The far commutation of a cell with a run of `6` deeper factors under `3` whiskers, the run first on the right. -/
theorem front_cell_comm_w3_r6 {Z₁ Z₂ Z₃ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ a' ≫ b' ≫ t₆ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a b t₀).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (γ ▷ t₀))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a' b' t₀).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₃)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₄)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₅)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₆)))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₃)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₄)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₅)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₆)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a b t₆).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (γ ▷ t₆))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a' b' t₆).hom))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (z))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆))

/-- The far commutation of a cell with a run of `9` deeper factors under `3` whiskers, the run first on the right. -/
theorem front_cell_comm_w3_r9 {Z₁ Z₂ Z₃ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ a' ≫ b' ≫ t₉ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a b t₀).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (γ ▷ t₀))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a' b' t₀).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₃)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₄)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₅)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₆)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₇)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₈)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₉)))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₃)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₄)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₅)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₆)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₇)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₈)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₉)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a b t₉).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (γ ▷ t₉))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a' b' t₉).hom))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (z))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉))

/-- The far commutation of a cell with a run of `12` deeper factors under `3` whiskers, the run first on the right. -/
theorem front_cell_comm_w3_r12 {Z₁ Z₂ Z₃ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ a' ≫ b' ≫ t₁₂ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a b t₀).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (γ ▷ t₀))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a' b' t₀).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₃)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₄)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₅)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₆)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₇)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₈)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₉)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁₀)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁₂)))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₃)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₄)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₅)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₆)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₇)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₈)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₉)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁₀)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a b t₁₂).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (γ ▷ t₁₂))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a' b' t₁₂).hom))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (z))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂))

/-- The far commutation of a cell with a run of `15` deeper factors under `3` whiskers, the run first on the right. -/
theorem front_cell_comm_w3_r15 {Z₁ Z₂ Z₃ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ t₁₃ t₁₄ t₁₅ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) (θ₁₃ : t₁₂ ⟶ t₁₃) (θ₁₄ : t₁₃ ⟶ t₁₄) (θ₁₅ : t₁₄ ⟶ t₁₅) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ a' ≫ b' ≫ t₁₅ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a b t₀).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (γ ▷ t₀))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a' b' t₀).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₃)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₄)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₅)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₆)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₇)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₈)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₉)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁₀)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁₃)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁₄)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a' ◁ (b' ◁ θ₁₅)))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₃)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₄)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₅)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₆)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₇)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₈)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₉)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁₀)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁₁)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁₃)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁₄)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (a ◁ (b ◁ θ₁₅)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a b t₁₅).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (γ ▷ t₁₅))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ a' b' t₁₅).hom))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (z))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂ ≫ θ₁₃ ≫ θ₁₄ ≫ θ₁₅))

/-- The far commutation of a cell with a run of `3` deeper factors under `4` whiskers, the run first on the right. -/
theorem front_cell_comm_w4_r3 {Z₁ Z₂ Z₃ Z₄ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ a' ≫ b' ≫ t₃ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a b t₀).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (γ ▷ t₀)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a' b' t₀).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₃))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₃))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a b t₃).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (γ ▷ t₃)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a' b' t₃).hom)))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (z)))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃))

/-- The far commutation of a cell with a run of `6` deeper factors under `4` whiskers, the run first on the right. -/
theorem front_cell_comm_w4_r6 {Z₁ Z₂ Z₃ Z₄ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ a' ≫ b' ≫ t₆ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a b t₀).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (γ ▷ t₀)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a' b' t₀).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₃))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₄))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₅))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₆))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₃))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₄))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₅))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₆))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a b t₆).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (γ ▷ t₆)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a' b' t₆).hom)))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (z)))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆))

/-- The far commutation of a cell with a run of `9` deeper factors under `4` whiskers, the run first on the right. -/
theorem front_cell_comm_w4_r9 {Z₁ Z₂ Z₃ Z₄ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ a' ≫ b' ≫ t₉ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a b t₀).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (γ ▷ t₀)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a' b' t₀).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₃))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₄))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₅))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₆))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₇))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₈))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₉))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₃))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₄))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₅))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₆))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₇))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₈))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₉))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a b t₉).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (γ ▷ t₉)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a' b' t₉).hom)))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (z)))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉))

/-- The far commutation of a cell with a run of `12` deeper factors under `4` whiskers, the run first on the right. -/
theorem front_cell_comm_w4_r12 {Z₁ Z₂ Z₃ Z₄ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ a' ≫ b' ≫ t₁₂ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a b t₀).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (γ ▷ t₀)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a' b' t₀).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₃))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₄))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₅))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₆))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₇))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₈))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₉))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁₀))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁₂))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₃))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₄))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₅))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₆))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₇))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₈))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₉))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁₀))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a b t₁₂).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (γ ▷ t₁₂)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a' b' t₁₂).hom)))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (z)))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂))

/-- The far commutation of a cell with a run of `15` deeper factors under `4` whiskers, the run first on the right. -/
theorem front_cell_comm_w4_r15 {Z₁ Z₂ Z₃ Z₄ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ t₁₃ t₁₄ t₁₅ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) (θ₁₃ : t₁₂ ⟶ t₁₃) (θ₁₄ : t₁₃ ⟶ t₁₄) (θ₁₅ : t₁₄ ⟶ t₁₅) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ a' ≫ b' ≫ t₁₅ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a b t₀).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (γ ▷ t₀)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a' b' t₀).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₃))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₄))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₅))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₆))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₇))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₈))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₉))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁₀))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁₃))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁₄))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a' ◁ (b' ◁ θ₁₅))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₃))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₄))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₅))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₆))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₇))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₈))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₉))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁₀))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁₁))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁₃))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁₄))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (a ◁ (b ◁ θ₁₅))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a b t₁₅).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (γ ▷ t₁₅)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ a' b' t₁₅).hom)))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (z)))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂ ≫ θ₁₃ ≫ θ₁₄ ≫ θ₁₅))

/-- The far commutation of a cell with a run of `3` deeper factors under `5` whiskers, the run first on the right. -/
theorem front_cell_comm_w5_r3 {Z₁ Z₂ Z₃ Z₄ Z₅ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ a' ≫ b' ≫ t₃ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a b t₀).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (γ ▷ t₀))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a' b' t₀).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₃)))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₃)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a b t₃).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (γ ▷ t₃))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a' b' t₃).hom))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (z))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃))

/-- The far commutation of a cell with a run of `6` deeper factors under `5` whiskers, the run first on the right. -/
theorem front_cell_comm_w5_r6 {Z₁ Z₂ Z₃ Z₄ Z₅ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ a' ≫ b' ≫ t₆ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a b t₀).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (γ ▷ t₀))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a' b' t₀).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₃)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₄)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₅)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₆)))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₃)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₄)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₅)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₆)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a b t₆).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (γ ▷ t₆))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a' b' t₆).hom))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (z))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆))

/-- The far commutation of a cell with a run of `9` deeper factors under `5` whiskers, the run first on the right. -/
theorem front_cell_comm_w5_r9 {Z₁ Z₂ Z₃ Z₄ Z₅ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ a' ≫ b' ≫ t₉ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a b t₀).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (γ ▷ t₀))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a' b' t₀).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₃)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₄)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₅)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₆)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₇)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₈)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₉)))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₃)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₄)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₅)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₆)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₇)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₈)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₉)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a b t₉).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (γ ▷ t₉))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a' b' t₉).hom))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (z))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉))

/-- The far commutation of a cell with a run of `12` deeper factors under `5` whiskers, the run first on the right. -/
theorem front_cell_comm_w5_r12 {Z₁ Z₂ Z₃ Z₄ Z₅ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ a' ≫ b' ≫ t₁₂ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a b t₀).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (γ ▷ t₀))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a' b' t₀).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₃)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₄)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₅)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₆)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₇)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₈)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₉)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁₀)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁₂)))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₃)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₄)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₅)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₆)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₇)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₈)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₉)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁₀)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a b t₁₂).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (γ ▷ t₁₂))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a' b' t₁₂).hom))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (z))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂))

/-- The far commutation of a cell with a run of `15` deeper factors under `5` whiskers, the run first on the right. -/
theorem front_cell_comm_w5_r15 {Z₁ Z₂ Z₃ Z₄ Z₅ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ t₁₃ t₁₄ t₁₅ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) (θ₁₃ : t₁₂ ⟶ t₁₃) (θ₁₄ : t₁₃ ⟶ t₁₄) (θ₁₅ : t₁₄ ⟶ t₁₅) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ a' ≫ b' ≫ t₁₅ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a b t₀).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (γ ▷ t₀))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a' b' t₀).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₃)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₄)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₅)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₆)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₇)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₈)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₉)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁₀)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁₃)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁₄)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a' ◁ (b' ◁ θ₁₅)))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₃)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₄)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₅)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₆)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₇)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₈)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₉)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁₀)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁₁)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁₃)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁₄)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (a ◁ (b ◁ θ₁₅)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a b t₁₅).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (γ ▷ t₁₅))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ a' b' t₁₅).hom))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (z))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂ ≫ θ₁₃ ≫ θ₁₄ ≫ θ₁₅))

/-- The far commutation of a cell with a run of `3` deeper factors under `6` whiskers, the run first on the right. -/
theorem front_cell_comm_w6_r3 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ a' ≫ b' ≫ t₃ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a b t₀).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (γ ▷ t₀)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a' b' t₀).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₃))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₃))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a b t₃).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (γ ▷ t₃)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a' b' t₃).hom)))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (z)))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃))

/-- The far commutation of a cell with a run of `6` deeper factors under `6` whiskers, the run first on the right. -/
theorem front_cell_comm_w6_r6 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ a' ≫ b' ≫ t₆ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a b t₀).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (γ ▷ t₀)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a' b' t₀).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₃))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₄))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₅))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₆))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₃))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₄))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₅))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₆))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a b t₆).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (γ ▷ t₆)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a' b' t₆).hom)))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (z)))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆))

/-- The far commutation of a cell with a run of `9` deeper factors under `6` whiskers, the run first on the right. -/
theorem front_cell_comm_w6_r9 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ a' ≫ b' ≫ t₉ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a b t₀).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (γ ▷ t₀)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a' b' t₀).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₃))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₄))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₅))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₆))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₇))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₈))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₉))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₃))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₄))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₅))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₆))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₇))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₈))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₉))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a b t₉).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (γ ▷ t₉)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a' b' t₉).hom)))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (z)))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉))

/-- The far commutation of a cell with a run of `12` deeper factors under `6` whiskers, the run first on the right. -/
theorem front_cell_comm_w6_r12 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ a' ≫ b' ≫ t₁₂ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a b t₀).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (γ ▷ t₀)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a' b' t₀).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₃))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₄))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₅))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₆))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₇))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₈))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₉))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁₀))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁₂))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₃))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₄))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₅))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₆))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₇))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₈))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₉))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁₀))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a b t₁₂).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (γ ▷ t₁₂)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a' b' t₁₂).hom)))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (z)))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂))

/-- The far commutation of a cell with a run of `15` deeper factors under `6` whiskers, the run first on the right. -/
theorem front_cell_comm_w6_r15 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ t₁₃ t₁₄ t₁₅ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) (θ₁₃ : t₁₂ ⟶ t₁₃) (θ₁₄ : t₁₃ ⟶ t₁₄) (θ₁₅ : t₁₄ ⟶ t₁₅) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ a' ≫ b' ≫ t₁₅ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a b t₀).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (γ ▷ t₀)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a' b' t₀).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₃))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₄))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₅))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₆))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₇))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₈))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₉))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁₀))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁₃))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁₄))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a' ◁ (b' ◁ θ₁₅))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₃))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₄))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₅))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₆))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₇))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₈))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₉))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁₀))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁₁))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁₃))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁₄))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (a ◁ (b ◁ θ₁₅))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a b t₁₅).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (γ ▷ t₁₅)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ a' b' t₁₅).hom)))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (z)))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂ ≫ θ₁₃ ≫ θ₁₄ ≫ θ₁₅))

/-- The far commutation of a cell with a run of `3` deeper factors under `7` whiskers, the run first on the right. -/
theorem front_cell_comm_w7_r3 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ Z₇) (f₇ : Z₇ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ ≫ a' ≫ b' ≫ t₃ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a b t₀).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (γ ▷ t₀))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a' b' t₀).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₃)))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₃)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a b t₃).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (γ ▷ t₃))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a' b' t₃).hom))))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (z))))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃))

/-- The far commutation of a cell with a run of `6` deeper factors under `7` whiskers, the run first on the right. -/
theorem front_cell_comm_w7_r6 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ Z₇) (f₇ : Z₇ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ ≫ a' ≫ b' ≫ t₆ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a b t₀).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (γ ▷ t₀))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a' b' t₀).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₃)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₄)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₅)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₆)))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₃)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₄)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₅)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₆)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a b t₆).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (γ ▷ t₆))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a' b' t₆).hom))))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (z))))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆))

/-- The far commutation of a cell with a run of `9` deeper factors under `7` whiskers, the run first on the right. -/
theorem front_cell_comm_w7_r9 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ Z₇) (f₇ : Z₇ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ ≫ a' ≫ b' ≫ t₉ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a b t₀).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (γ ▷ t₀))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a' b' t₀).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₃)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₄)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₅)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₆)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₇)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₈)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₉)))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₃)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₄)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₅)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₆)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₇)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₈)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₉)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a b t₉).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (γ ▷ t₉))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a' b' t₉).hom))))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (z))))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉))

/-- The far commutation of a cell with a run of `12` deeper factors under `7` whiskers, the run first on the right. -/
theorem front_cell_comm_w7_r12 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ Z₇) (f₇ : Z₇ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ ≫ a' ≫ b' ≫ t₁₂ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a b t₀).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (γ ▷ t₀))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a' b' t₀).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₃)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₄)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₅)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₆)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₇)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₈)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₉)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁₀)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁₂)))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₃)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₄)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₅)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₆)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₇)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₈)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₉)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁₀)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a b t₁₂).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (γ ▷ t₁₂))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a' b' t₁₂).hom))))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (z))))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂))

/-- The far commutation of a cell with a run of `15` deeper factors under `7` whiskers, the run first on the right. -/
theorem front_cell_comm_w7_r15 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ P Q R S U : C} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ Z₇) (f₇ : Z₇ ⟶ P) {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R}
    (γ : a ≫ b ⟶ a' ≫ b') {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ t₁₀ t₁₁ t₁₂ t₁₃ t₁₄ t₁₅ : R ⟶ U} (θ₁ : t₀ ⟶ t₁) (θ₂ : t₁ ⟶ t₂) (θ₃ : t₂ ⟶ t₃) (θ₄ : t₃ ⟶ t₄) (θ₅ : t₄ ⟶ t₅) (θ₆ : t₅ ⟶ t₆) (θ₇ : t₆ ⟶ t₇) (θ₈ : t₇ ⟶ t₈) (θ₉ : t₈ ⟶ t₉) (θ₁₀ : t₉ ⟶ t₁₀) (θ₁₁ : t₁₀ ⟶ t₁₁) (θ₁₂ : t₁₁ ⟶ t₁₂) (θ₁₃ : t₁₂ ⟶ t₁₃) (θ₁₄ : t₁₃ ⟶ t₁₄) (θ₁₅ : t₁₄ ⟶ t₁₅) {v : Z₁ ⟶ U}
    (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ ≫ a' ≫ b' ≫ t₁₅ ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a b t₀).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (γ ▷ t₀))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a' b' t₀).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₃)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₄)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₅)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₆)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₇)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₈)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₉)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁₀)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁₃)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁₄)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a' ◁ (b' ◁ θ₁₅)))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₃)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₄)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₅)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₆)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₇)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₈)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₉)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁₀)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁₁)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁₂)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁₃)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁₄)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (a ◁ (b ◁ θ₁₅)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a b t₁₅).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (γ ▷ t₁₅))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ a' b' t₁₅).hom))))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (z))))))) ≫ h) (front_cell_comm₂ γ (θ₁ ≫ θ₂ ≫ θ₃ ≫ θ₄ ≫ θ₅ ≫ θ₆ ≫ θ₇ ≫ θ₈ ≫ θ₉ ≫ θ₁₀ ≫ θ₁₁ ≫ θ₁₂ ≫ θ₁₃ ≫ θ₁₄ ≫ θ₁₅))

end Generic

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open MonoidalBicategory

/-- `swap_rest_of` under `0` whiskers, both sides in the distributed form. -/
theorem swap_rest_of_w0 {X R' R'' R₁ P Q Q' Q₁ T : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : X ⟶ T} (h : S ≫ A₁' ≫ A₂' ≫ rest ⟶ v) :
    (α_ _ _ _).inv ≫ G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom ≫ F₁' ◁ (α_ _ _ _).inv ≫ F₁' ◁ (C₂'.hom ▷ rest) ≫ F₁' ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ C₁'.hom ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom ≫ h =
      F₁ ◁ (α_ _ _ _).inv ≫ F₁ ◁ (C₂.hom ▷ rest) ≫ F₁ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫ (α_ _ _ _).hom ≫ S ◁ (α_ _ _ _).inv ≫ S ◁ (DD.hom ▷ rest) ≫ S ◁ (α_ _ _ _).hom ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => z ≫ h) (swap_rest_of H rest)

/-- `swap_rest_of` under `1` whisker, both sides in the distributed form. -/
theorem swap_rest_of_w1 {Z₁ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ S ≫ A₁' ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ ((α_ _ _ _).inv) ≫ f₁ ◁ (G.hom ▷ (S'' ≫ rest)) ≫ f₁ ◁ ((α_ _ _ _).hom) ≫ f₁ ◁ (F₁' ◁ (α_ _ _ _).inv) ≫ f₁ ◁ (F₁' ◁ (C₂'.hom ▷ rest)) ≫ f₁ ◁ (F₁' ◁ (α_ _ _ _).hom) ≫ f₁ ◁ ((α_ _ _ _).inv) ≫ f₁ ◁ (C₁'.hom ▷ (A₂' ≫ rest)) ≫ f₁ ◁ ((α_ _ _ _).hom) ≫ h =
      f₁ ◁ (F₁ ◁ (α_ _ _ _).inv) ≫ f₁ ◁ (F₁ ◁ (C₂.hom ▷ rest)) ≫ f₁ ◁ (F₁ ◁ (α_ _ _ _).hom) ≫ f₁ ◁ ((α_ _ _ _).inv) ≫ f₁ ◁ (C₁.hom ▷ (A₂ ≫ rest)) ≫ f₁ ◁ ((α_ _ _ _).hom) ≫ f₁ ◁ (S ◁ (α_ _ _ _).inv) ≫ f₁ ◁ (S ◁ (DD.hom ▷ rest)) ≫ f₁ ◁ (S ◁ (α_ _ _ _).hom) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (z) ≫ h) (swap_rest_of H rest)

/-- `swap_rest_of` under `2` whiskers, both sides in the distributed form. -/
theorem swap_rest_of_w2 {Z₁ Z₂ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ S ≫ A₁' ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ ((α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (G.hom ▷ (S'' ≫ rest))) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).hom)) ≫ f₁ ◁ (f₂ ◁ (F₁' ◁ (α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (F₁' ◁ (C₂'.hom ▷ rest))) ≫ f₁ ◁ (f₂ ◁ (F₁' ◁ (α_ _ _ _).hom)) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (C₁'.hom ▷ (A₂' ≫ rest))) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).hom)) ≫ h =
      f₁ ◁ (f₂ ◁ (F₁ ◁ (α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (F₁ ◁ (C₂.hom ▷ rest))) ≫ f₁ ◁ (f₂ ◁ (F₁ ◁ (α_ _ _ _).hom)) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (C₁.hom ▷ (A₂ ≫ rest))) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).hom)) ≫ f₁ ◁ (f₂ ◁ (S ◁ (α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (S ◁ (DD.hom ▷ rest))) ≫ f₁ ◁ (f₂ ◁ (S ◁ (α_ _ _ _).hom)) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (z)) ≫ h) (swap_rest_of H rest)

/-- `swap_rest_of` under `3` whiskers, both sides in the distributed form. -/
theorem swap_rest_of_w3 {Z₁ Z₂ Z₃ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ S ≫ A₁' ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (G.hom ▷ (S'' ≫ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁' ◁ (α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁' ◁ (C₂'.hom ▷ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁' ◁ (α_ _ _ _).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (C₁'.hom ▷ (A₂' ≫ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).hom))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁ ◁ (α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁ ◁ (C₂.hom ▷ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁ ◁ (α_ _ _ _).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (C₁.hom ▷ (A₂ ≫ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (S ◁ (α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (S ◁ (DD.hom ▷ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (S ◁ (α_ _ _ _).hom))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (z))) ≫ h) (swap_rest_of H rest)

/-- `swap_rest_of` under `4` whiskers, both sides in the distributed form. -/
theorem swap_rest_of_w4 {Z₁ Z₂ Z₃ Z₄ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ S ≫ A₁' ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (G.hom ▷ (S'' ≫ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁' ◁ (α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁' ◁ (C₂'.hom ▷ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁' ◁ (α_ _ _ _).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (C₁'.hom ▷ (A₂' ≫ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).hom)))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁ ◁ (α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁ ◁ (C₂.hom ▷ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁ ◁ (α_ _ _ _).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (C₁.hom ▷ (A₂ ≫ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (S ◁ (α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (S ◁ (DD.hom ▷ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (S ◁ (α_ _ _ _).hom)))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (z)))) ≫ h) (swap_rest_of H rest)

/-- `swap_rest_of` under `5` whiskers, both sides in the distributed form. -/
theorem swap_rest_of_w5 {Z₁ Z₂ Z₃ Z₄ Z₅ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ S ≫ A₁' ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (G.hom ▷ (S'' ≫ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁' ◁ (α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁' ◁ (C₂'.hom ▷ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁' ◁ (α_ _ _ _).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (C₁'.hom ▷ (A₂' ≫ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).hom))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁ ◁ (α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁ ◁ (C₂.hom ▷ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁ ◁ (α_ _ _ _).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (C₁.hom ▷ (A₂ ≫ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (S ◁ (α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (S ◁ (DD.hom ▷ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (S ◁ (α_ _ _ _).hom))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (z))))) ≫ h) (swap_rest_of H rest)

/-- `swap_rest_of` under `6` whiskers, both sides in the distributed form. -/
theorem swap_rest_of_w6 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ S ≫ A₁' ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (G.hom ▷ (S'' ≫ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁' ◁ (α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁' ◁ (C₂'.hom ▷ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁' ◁ (α_ _ _ _).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (C₁'.hom ▷ (A₂' ≫ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).hom)))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁ ◁ (α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁ ◁ (C₂.hom ▷ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁ ◁ (α_ _ _ _).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (C₁.hom ▷ (A₂ ≫ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (S ◁ (α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (S ◁ (DD.hom ▷ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (S ◁ (α_ _ _ _).hom)))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (z)))))) ≫ h) (swap_rest_of H rest)

/-- `swap_rest_of` under `7` whiskers, both sides in the distributed form. -/
theorem swap_rest_of_w7 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ Z₇) (f₇ : Z₇ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ ≫ S ≫ A₁' ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (G.hom ▷ (S'' ≫ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁' ◁ (α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁' ◁ (C₂'.hom ▷ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁' ◁ (α_ _ _ _).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (C₁'.hom ▷ (A₂' ≫ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).hom))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁ ◁ (α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁ ◁ (C₂.hom ▷ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁ ◁ (α_ _ _ _).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (C₁.hom ▷ (A₂ ≫ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (S ◁ (α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (S ◁ (DD.hom ▷ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (S ◁ (α_ _ _ _).hom))))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (z))))))) ≫ h) (swap_rest_of H rest)


/-! ### The inverse-pass variants (v3)

The walk blocks of the right identity run some movers in the opposite orientation: a box passes a letter backwards and the
swap or split happens with the box on the other side. `swap_rest_of_inv`, the library's `split_rest_of_inv` and their
whiskered forms are the rewriting lemmas for those blocks; `IsModif.toH` reads a modification as their hypothesis. -/

omit [BraidedMonoidalBicategory B] in
/-- A modification between two squares, read as the hypothesis of the inverse-pass swap and split lemmas: the inverted
and reversed modification equation. -/
theorem IsModif.toH {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S} {n : x ≫ s ≅ t ≫ y}
    {n' : x ≫ s' ≅ t' ≫ y} {θ : s ≅ s'} {θ' : t ≅ t'} (h : IsModif n n' θ.hom θ'.hom) :
    θ'.inv ▷ y ≫ n.inv = n'.inv ≫ x ◁ θ.inv := by
  have e := h.eq
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at e
  have e2 := congrArg (fun z => θ'.inv ▷ y ≫ z ≫ x ◁ θ.inv) e
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id,
    inv_hom_whiskerRight_assoc] at e2
  exact e2

omit [BraidedMonoidalBicategory B] in
/-- A modification between two squares, read as the hypothesis of the split lemmas whose split cell is a `.hom`
(`split_rest_of_inv`): the inverted modification equation. -/
theorem IsModif.toH' {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S} {n : x ≫ s ≅ t ≫ y}
    {n' : x ≫ s' ≅ t' ≫ y} {θ : s ≅ s'} {θ' : t ≅ t'} (h : IsModif n n' θ.hom θ'.hom) :
    θ'.hom ▷ y ≫ n'.inv = n.inv ≫ x ◁ θ.hom := by
  have e := h.eq
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at e
  exact e.symm

/-- `swap_rest_of` with the first and the last carry inverted: the mover passes `F₂` backwards, the swap acts, the mover
passes `F₂'` forwards, against: the mover passes `F₁` forwards, the swap acts, the mover passes `F₁'` backwards. -/
theorem swap_rest_of_inv {X R' R'' R₁ P Q Q' Q₁ T : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁} {F₂' : R₁ ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁} {A₂' : Q₁ ⟶ Q}
    {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) :
    F₁ ◁ ((α_ _ _ _).inv ≫ C₂.inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom ≫
        F₁' ◁ ((α_ _ _ _).inv ≫ C₂'.hom ▷ rest ≫ (α_ _ _ _).hom) =
      (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫ (α_ _ _ _).hom ≫
        S ◁ ((α_ _ _ _).inv ≫ DD.hom ▷ rest ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ C₁'.inv ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom := by
  have h := congrArg (fun z => F₁ ◁ ((α_ _ _ _).inv ≫ C₂.inv ▷ rest ≫ (α_ _ _ _).hom) ≫ z ≫
    ((α_ _ _ _).inv ≫ C₁'.inv ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom)) (swap_rest_of H rest)
  simp only [Category.assoc] at h
  rw [← whiskerLeft_comp_assoc] at h
  simp only [Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp, whiskerLeft_id, Category.assoc] at h
  exact h

/-- `swap_rest_of_inv` under `0` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem swap_rest_of_inv_w0 {X R' R'' R₁ P Q Q' Q₁ T : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : X ⟶ T} (h : F₁' ≫ S₁ ≫ A₂' ≫ rest ⟶ v) :
    F₁ ◁ (α_ _ _ _).inv ≫ F₁ ◁ (C₂.inv ▷ rest) ≫ F₁ ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom ≫ F₁' ◁ (α_ _ _ _).inv ≫ F₁' ◁ (C₂'.hom ▷ rest) ≫ F₁' ◁ (α_ _ _ _).hom ≫ h =
      (α_ _ _ _).inv ≫ C₁.hom ▷ (A₂ ≫ rest) ≫ (α_ _ _ _).hom ≫ S ◁ (α_ _ _ _).inv ≫ S ◁ (DD.hom ▷ rest) ≫ S ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ C₁'.inv ▷ (A₂' ≫ rest) ≫ (α_ _ _ _).hom ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => z ≫ h) (swap_rest_of_inv H rest)

/-- `swap_rest_of_inv` under `1` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem swap_rest_of_inv_w1 {Z₁ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ F₁' ≫ S₁ ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (F₁ ◁ (α_ _ _ _).inv) ≫ f₁ ◁ (F₁ ◁ (C₂.inv ▷ rest)) ≫ f₁ ◁ (F₁ ◁ (α_ _ _ _).hom) ≫ f₁ ◁ ((α_ _ _ _).inv) ≫ f₁ ◁ (G.hom ▷ (S'' ≫ rest)) ≫ f₁ ◁ ((α_ _ _ _).hom) ≫ f₁ ◁ (F₁' ◁ (α_ _ _ _).inv) ≫ f₁ ◁ (F₁' ◁ (C₂'.hom ▷ rest)) ≫ f₁ ◁ (F₁' ◁ (α_ _ _ _).hom) ≫ h =
      f₁ ◁ ((α_ _ _ _).inv) ≫ f₁ ◁ (C₁.hom ▷ (A₂ ≫ rest)) ≫ f₁ ◁ ((α_ _ _ _).hom) ≫ f₁ ◁ (S ◁ (α_ _ _ _).inv) ≫ f₁ ◁ (S ◁ (DD.hom ▷ rest)) ≫ f₁ ◁ (S ◁ (α_ _ _ _).hom) ≫ f₁ ◁ ((α_ _ _ _).inv) ≫ f₁ ◁ (C₁'.inv ▷ (A₂' ≫ rest)) ≫ f₁ ◁ ((α_ _ _ _).hom) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (z) ≫ h) (swap_rest_of_inv H rest)

/-- `swap_rest_of_inv` under `2` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem swap_rest_of_inv_w2 {Z₁ Z₂ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ F₁' ≫ S₁ ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (F₁ ◁ (α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (F₁ ◁ (C₂.inv ▷ rest))) ≫ f₁ ◁ (f₂ ◁ (F₁ ◁ (α_ _ _ _).hom)) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (G.hom ▷ (S'' ≫ rest))) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).hom)) ≫ f₁ ◁ (f₂ ◁ (F₁' ◁ (α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (F₁' ◁ (C₂'.hom ▷ rest))) ≫ f₁ ◁ (f₂ ◁ (F₁' ◁ (α_ _ _ _).hom)) ≫ h =
      f₁ ◁ (f₂ ◁ ((α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (C₁.hom ▷ (A₂ ≫ rest))) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).hom)) ≫ f₁ ◁ (f₂ ◁ (S ◁ (α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (S ◁ (DD.hom ▷ rest))) ≫ f₁ ◁ (f₂ ◁ (S ◁ (α_ _ _ _).hom)) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (C₁'.inv ▷ (A₂' ≫ rest))) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).hom)) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (z)) ≫ h) (swap_rest_of_inv H rest)

/-- `swap_rest_of_inv` under `3` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem swap_rest_of_inv_w3 {Z₁ Z₂ Z₃ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ F₁' ≫ S₁ ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁ ◁ (α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁ ◁ (C₂.inv ▷ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁ ◁ (α_ _ _ _).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (G.hom ▷ (S'' ≫ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁' ◁ (α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁' ◁ (C₂'.hom ▷ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁' ◁ (α_ _ _ _).hom))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (C₁.hom ▷ (A₂ ≫ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (S ◁ (α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (S ◁ (DD.hom ▷ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (S ◁ (α_ _ _ _).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (C₁'.inv ▷ (A₂' ≫ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).hom))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (z))) ≫ h) (swap_rest_of_inv H rest)

/-- `swap_rest_of_inv` under `4` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem swap_rest_of_inv_w4 {Z₁ Z₂ Z₃ Z₄ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ F₁' ≫ S₁ ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁ ◁ (α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁ ◁ (C₂.inv ▷ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁ ◁ (α_ _ _ _).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (G.hom ▷ (S'' ≫ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁' ◁ (α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁' ◁ (C₂'.hom ▷ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁' ◁ (α_ _ _ _).hom)))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (C₁.hom ▷ (A₂ ≫ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (S ◁ (α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (S ◁ (DD.hom ▷ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (S ◁ (α_ _ _ _).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (C₁'.inv ▷ (A₂' ≫ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).hom)))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (z)))) ≫ h) (swap_rest_of_inv H rest)

/-- `swap_rest_of_inv` under `5` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem swap_rest_of_inv_w5 {Z₁ Z₂ Z₃ Z₄ Z₅ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ F₁' ≫ S₁ ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁ ◁ (α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁ ◁ (C₂.inv ▷ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁ ◁ (α_ _ _ _).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (G.hom ▷ (S'' ≫ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁' ◁ (α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁' ◁ (C₂'.hom ▷ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁' ◁ (α_ _ _ _).hom))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (C₁.hom ▷ (A₂ ≫ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (S ◁ (α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (S ◁ (DD.hom ▷ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (S ◁ (α_ _ _ _).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (C₁'.inv ▷ (A₂' ≫ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).hom))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (z))))) ≫ h) (swap_rest_of_inv H rest)

/-- `swap_rest_of_inv` under `6` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem swap_rest_of_inv_w6 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ F₁' ≫ S₁ ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁ ◁ (α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁ ◁ (C₂.inv ▷ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁ ◁ (α_ _ _ _).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (G.hom ▷ (S'' ≫ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁' ◁ (α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁' ◁ (C₂'.hom ▷ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁' ◁ (α_ _ _ _).hom)))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (C₁.hom ▷ (A₂ ≫ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (S ◁ (α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (S ◁ (DD.hom ▷ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (S ◁ (α_ _ _ _).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (C₁'.inv ▷ (A₂' ≫ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).hom)))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (z)))))) ≫ h) (swap_rest_of_inv H rest)

/-- `swap_rest_of_inv` under `7` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem swap_rest_of_inv_w7 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ X R' R'' R₁ P Q Q' Q₁ T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ Z₇) (f₇ : Z₇ ⟶ X) {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁}
    {F₂' : R₁ ⟶ R''} {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁}
    {A₂' : Q₁ ⟶ Q} {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom) (rest : Q ⟶ T)
    {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ ≫ F₁' ≫ S₁ ≫ A₂' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁ ◁ (α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁ ◁ (C₂.inv ▷ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁ ◁ (α_ _ _ _).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (G.hom ▷ (S'' ≫ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁' ◁ (α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁' ◁ (C₂'.hom ▷ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁' ◁ (α_ _ _ _).hom))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (C₁.hom ▷ (A₂ ≫ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (S ◁ (α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (S ◁ (DD.hom ▷ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (S ◁ (α_ _ _ _).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (C₁'.inv ▷ (A₂' ≫ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).hom))))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (z))))))) ≫ h) (swap_rest_of_inv H rest)

/-- `split_rest_of_inv` under `0` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem split_rest_of_inv_w0 {X R' R'' P Q Q' T : B} {F : X ⟶ R''} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {G : F ≅ F₁ ≫ F₂} {C : F ≫ S'' ≅ S ≫ A}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A ≅ A₁ ≫ A₂}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = C.hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) {v : X ⟶ T} (h : F₁ ≫ F₂ ≫ S'' ≫ rest ⟶ v) :
    (α_ _ _ _).inv ≫ C.inv ▷ rest ≫ (α_ _ _ _).hom ≫ G.hom ▷ (S'' ≫ rest) ≫ (α_ _ _ _).hom ≫ h =
      S ◁ (DD.hom ▷ rest) ≫ S ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv ≫ C₁.inv ▷ (A₂ ≫ rest) ≫ (α_ _ _ _).hom ≫ F₁ ◁ (α_ _ _ _).inv ≫ F₁ ◁ (C₂.inv ▷ rest) ≫ F₁ ◁ (α_ _ _ _).hom ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => z ≫ h) (split_rest_of_inv H rest)

/-- `split_rest_of_inv` under `1` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem split_rest_of_inv_w1 {Z₁ X R' R'' P Q Q' T : B} (f₁ : Z₁ ⟶ X) {F : X ⟶ R''} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {G : F ≅ F₁ ≫ F₂} {C : F ≫ S'' ≅ S ≫ A}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A ≅ A₁ ≫ A₂}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = C.hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) {v : Z₁ ⟶ T} (h : f₁ ≫ F₁ ≫ F₂ ≫ S'' ≫ rest ⟶ v) :
    f₁ ◁ ((α_ _ _ _).inv) ≫ f₁ ◁ (C.inv ▷ rest) ≫ f₁ ◁ ((α_ _ _ _).hom) ≫ f₁ ◁ (G.hom ▷ (S'' ≫ rest)) ≫ f₁ ◁ ((α_ _ _ _).hom) ≫ h =
      f₁ ◁ (S ◁ (DD.hom ▷ rest)) ≫ f₁ ◁ (S ◁ (α_ _ _ _).hom) ≫ f₁ ◁ ((α_ _ _ _).inv) ≫ f₁ ◁ (C₁.inv ▷ (A₂ ≫ rest)) ≫ f₁ ◁ ((α_ _ _ _).hom) ≫ f₁ ◁ (F₁ ◁ (α_ _ _ _).inv) ≫ f₁ ◁ (F₁ ◁ (C₂.inv ▷ rest)) ≫ f₁ ◁ (F₁ ◁ (α_ _ _ _).hom) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (z) ≫ h) (split_rest_of_inv H rest)

/-- `split_rest_of_inv` under `2` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem split_rest_of_inv_w2 {Z₁ Z₂ X R' R'' P Q Q' T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ X) {F : X ⟶ R''} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {G : F ≅ F₁ ≫ F₂} {C : F ≫ S'' ≅ S ≫ A}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A ≅ A₁ ≫ A₂}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = C.hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ F₁ ≫ F₂ ≫ S'' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ ((α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (C.inv ▷ rest)) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).hom)) ≫ f₁ ◁ (f₂ ◁ (G.hom ▷ (S'' ≫ rest))) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).hom)) ≫ h =
      f₁ ◁ (f₂ ◁ (S ◁ (DD.hom ▷ rest))) ≫ f₁ ◁ (f₂ ◁ (S ◁ (α_ _ _ _).hom)) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (C₁.inv ▷ (A₂ ≫ rest))) ≫ f₁ ◁ (f₂ ◁ ((α_ _ _ _).hom)) ≫ f₁ ◁ (f₂ ◁ (F₁ ◁ (α_ _ _ _).inv)) ≫ f₁ ◁ (f₂ ◁ (F₁ ◁ (C₂.inv ▷ rest))) ≫ f₁ ◁ (f₂ ◁ (F₁ ◁ (α_ _ _ _).hom)) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (z)) ≫ h) (split_rest_of_inv H rest)

/-- `split_rest_of_inv` under `3` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem split_rest_of_inv_w3 {Z₁ Z₂ Z₃ X R' R'' P Q Q' T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ X) {F : X ⟶ R''} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {G : F ≅ F₁ ≫ F₂} {C : F ≫ S'' ≅ S ≫ A}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A ≅ A₁ ≫ A₂}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = C.hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ F₁ ≫ F₂ ≫ S'' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (C.inv ▷ rest))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (G.hom ▷ (S'' ≫ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).hom))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (S ◁ (DD.hom ▷ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (S ◁ (α_ _ _ _).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (C₁.inv ▷ (A₂ ≫ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ ((α_ _ _ _).hom))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁ ◁ (α_ _ _ _).inv))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁ ◁ (C₂.inv ▷ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (F₁ ◁ (α_ _ _ _).hom))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (z))) ≫ h) (split_rest_of_inv H rest)

/-- `split_rest_of_inv` under `4` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem split_rest_of_inv_w4 {Z₁ Z₂ Z₃ Z₄ X R' R'' P Q Q' T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ X) {F : X ⟶ R''} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {G : F ≅ F₁ ≫ F₂} {C : F ≫ S'' ≅ S ≫ A}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A ≅ A₁ ≫ A₂}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = C.hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ F₁ ≫ F₂ ≫ S'' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (C.inv ▷ rest)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (G.hom ▷ (S'' ≫ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).hom)))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (S ◁ (DD.hom ▷ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (S ◁ (α_ _ _ _).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (C₁.inv ▷ (A₂ ≫ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ ((α_ _ _ _).hom)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁ ◁ (α_ _ _ _).inv)))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁ ◁ (C₂.inv ▷ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (F₁ ◁ (α_ _ _ _).hom)))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (z)))) ≫ h) (split_rest_of_inv H rest)

/-- `split_rest_of_inv` under `5` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem split_rest_of_inv_w5 {Z₁ Z₂ Z₃ Z₄ Z₅ X R' R'' P Q Q' T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ X) {F : X ⟶ R''} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {G : F ≅ F₁ ≫ F₂} {C : F ≫ S'' ≅ S ≫ A}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A ≅ A₁ ≫ A₂}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = C.hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ F₁ ≫ F₂ ≫ S'' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (C.inv ▷ rest))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (G.hom ▷ (S'' ≫ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).hom))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (S ◁ (DD.hom ▷ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (S ◁ (α_ _ _ _).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (C₁.inv ▷ (A₂ ≫ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ ((α_ _ _ _).hom))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁ ◁ (α_ _ _ _).inv))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁ ◁ (C₂.inv ▷ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (F₁ ◁ (α_ _ _ _).hom))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (z))))) ≫ h) (split_rest_of_inv H rest)

/-- `split_rest_of_inv` under `6` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem split_rest_of_inv_w6 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ X R' R'' P Q Q' T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ X) {F : X ⟶ R''} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {G : F ≅ F₁ ≫ F₂} {C : F ≫ S'' ≅ S ≫ A}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A ≅ A₁ ≫ A₂}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = C.hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ F₁ ≫ F₂ ≫ S'' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (C.inv ▷ rest)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (G.hom ▷ (S'' ≫ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).hom)))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (S ◁ (DD.hom ▷ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (S ◁ (α_ _ _ _).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (C₁.inv ▷ (A₂ ≫ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ ((α_ _ _ _).hom)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁ ◁ (α_ _ _ _).inv)))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁ ◁ (C₂.inv ▷ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (F₁ ◁ (α_ _ _ _).hom)))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (z)))))) ≫ h) (split_rest_of_inv H rest)

/-- `split_rest_of_inv` under `7` whiskers, both sides distributed, with a trailing factor `h`. -/
theorem split_rest_of_inv_w7 {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ X R' R'' P Q Q' T : B} (f₁ : Z₁ ⟶ Z₂) (f₂ : Z₂ ⟶ Z₃) (f₃ : Z₃ ⟶ Z₄) (f₄ : Z₄ ⟶ Z₅) (f₅ : Z₅ ⟶ Z₆) (f₆ : Z₆ ⟶ Z₇) (f₇ : Z₇ ⟶ X) {F : X ⟶ R''} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S : X ⟶ P} {A : P ⟶ Q} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {G : F ≅ F₁ ≫ F₂} {C : F ≫ S'' ≅ S ≫ A}
    {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂} {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A ≅ A₁ ≫ A₂}
    (H : G.hom ▷ S'' ≫ (squarePaste C₁ C₂).hom = C.hom ≫ S ◁ DD.hom) (rest : Q ⟶ T) {v : Z₁ ⟶ T} (h : f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ ≫ F₁ ≫ F₂ ≫ S'' ≫ rest ⟶ v) :
    f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (C.inv ▷ rest))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (G.hom ▷ (S'' ≫ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).hom))))))) ≫ h =
      f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (S ◁ (DD.hom ▷ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (S ◁ (α_ _ _ _).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (C₁.inv ▷ (A₂ ≫ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ ((α_ _ _ _).hom))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁ ◁ (α_ _ _ _).inv))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁ ◁ (C₂.inv ▷ rest)))))))) ≫ f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (F₁ ◁ (α_ _ _ _).hom))))))) ≫ h := by
  simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
    congrArg (fun z => f₁ ◁ (f₂ ◁ (f₃ ◁ (f₄ ◁ (f₅ ◁ (f₆ ◁ (f₇ ◁ (z))))))) ≫ h) (split_rest_of_inv H rest)

end Braided

end Cattrace
