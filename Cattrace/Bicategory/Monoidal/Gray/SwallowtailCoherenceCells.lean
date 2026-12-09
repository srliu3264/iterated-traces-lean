import Cattrace.Bicategory.Monoidal.Gray.SwallowtailLeftSide
import Cattrace.Bicategory.Monoidal.Gray.SwallowtailRightSide
import Cattrace.Bicategory.Monoidal.Gray.InterchangerComp
import Cattrace.Bicategory.Monoidal.Gray.InterchangerTensor

/-!
# The coherence cells of the Gray Swallowtail agree: `K_L = K_R`

DAG node `lem_gray_swallowtail_coherence_cells` (step 7 of `pstragowski_thm_strictification_gray_case`,
part (1)), in its own module; the theorem was stated (stage 2, G3, 2026-10-25) and proved (stage 3, G3,
2026-10-25) with its docstring carrying the node's seven-step proof, which the Lean proof follows step by step
through a calculus of heterogeneous equality of 2-cells up to the casts of the Gray monoid. Source: Pstrągowski, *On dualizable objects in monoidal
bicategories*, `literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`,
proof of Theorem `thm:strictification_for_dual_pairs` for Gray monoids, lines 1112-1245 ("Now we only
have to verify that the coherence cells on both sides coincide … one rewrites [the two pasting diagrams]
using the compatibility of the interchanger with composition. Coherence now applies to any of the inside
regions of the right hand sides and we are done.").

## Statement

`B` is a Gray monoid (`[MonoidalBicategory B] [IsGrayMonoid B]`, `Cattrace.Bicategory.Monoidal.Gray`) and
`p : DualPair L R` a dual pair `(L, R, e, c, α, β)` with `g := triangleOneCell c e = l•_R ⊙ (c ⊗ R) ⊙ a ⊙
(R ⊗ e) ⊙ r_R` (the target of `β = p.cuspR`). The two composites of coherence cells `K_L, K_R : g ⊙ g ⇒ Z`
of the node are the data `kL` of `Cattrace.Bicategory.Monoidal.Gray.SwallowtailLeftSide` (node
`lem_gray_swallowtail_left_side`: `K_L = a° ; (S ◁ Σ_{g,e}⁻¹) ; a°⁻¹ ; ((Σ_{c,c⊗R}⁻¹ ▷ (R ⊗ e ⊗ LR)) ▷ E₁)`)
and `kR` of `Cattrace.Bicategory.Monoidal.Gray.SwallowtailRightSide` (node
`lem_gray_swallowtail_right_side`: `K_R = a° ; (Σ_{c,g}⁻¹ ▷ E₁) ; (S ◁ ((RL ⊗ c ⊗ R) ◁ (R ⊗ Σ_{e,e})⁻¹))`),
both with target the word `Z p = zWord p = S ⊙ (RL ⊗ c ⊗ R) ⊙ (R ⊗ ((e ⊗ LR) ⊙ (I ⊗ e))) ⊙ r_R` of the
right-side module, with the casts (`eqToHom`) of the Gray monoid between the factors (`kL` carries
`Σ_{c,c⊗R}⁻¹ = (sigmaCS p).inv` in its cell `sigmaCellL`, `kR` carries `Σ_{c,g}⁻¹ = (sigmaCG p).inv` and
`(R ⊗ Σ_{e,e})⁻¹` in its cell `sigmaCell`). The claim is `kL p = kR p`.

The identification `Σ_{e,e} = evInterchange` of the node's step 3 is `evInterchange_eq_interchanger` of
`Cattrace.Bicategory.Monoidal.GraySwallowtailForm` (reached through the right-side module): the interchange
region of the Swallowtail composite (E), which `kR` carries as `(tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ
p.evInterchange.inv)`, is the Gray interchanger `interchanger e e`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory.DualPair

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] [IsGrayMonoid B]
variable {L R : B} (p : DualPair L R)

/-- `U_X ⊗ k` for 0-cells `X = X'` equal in the Gray monoid (the mirror of `tensorHom_id_cast`). -/
private theorem id_tensorHom_cast {X X' : B} (h : X = X') {Y Y' : B} (k : Y ⟶ Y') :
    𝟙 X ⊗ₘ k = eqToHom (congrArg (· ⊗ Y) h) ≫ (𝟙 X' ⊗ₘ k) ≫ eqToHom (congrArg (· ⊗ Y') h).symm := by
  subst h; simp

/-! The data of the interchange square (step 7): `η = Σ_{c,S}⁻¹` acts on the block `(I ⊗ S) ⊙ (c ⊗ RLR)` of
the word, `θ = (R ⊗ Σ_{e,e})⁻¹` on the block `R ⊗ ((LR ⊗ e) ⊙ (e ⊗ I))`; `exU`, `exM`, `exV` are the
prefix, the middle cast and the suffix of `zWord` around them (the casts are those of `sigmaCell`). -/

private abbrev exU : R ⟶ unitObj B ⊗ (unitObj B ⊗ R) := lunitInv R ≫ eqToHom (ir_eq_i_ir R)

private abbrev exM : (R ⊗ L) ⊗ ((R ⊗ L) ⊗ R) ⟶ R ⊗ ((L ⊗ R) ⊗ (L ⊗ R)) :=
  eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R))

private abbrev exV : R ⊗ (unitObj B ⊗ unitObj B) ⟶ R := eqToHom (r_ii_eq_r_i (R := R)) ≫ runit R

/-- The 1-cell normalizer for the words of this proof: unfold the words, split the composites under `⊗`,
turn every structural 1-cell into a cast, bring the atoms `c ⊗ R`, `c ⊗ R(LR)`, `RL ⊗ (c ⊗ R)`, `R ⊗ e`,
`R(LR) ⊗ e`, `R ⊗ (e ⊗ LR)` to one bracketing each, and merge the casts. -/
local macro "gray_cells" : tactic => `(tactic| simp only [triangleOneCell, sWord, eOne, tailWord, aWord,
  phiTail, phiIn, phiG, phiSplit, phiOut, psiIn, psiG, psiSplit, zWord, exU, exM, exV, comp_tensorHom_id, id_tensorHom_comp, tensorHom_assoc, id_tensorHom,
  tensorHom_id, lunit_eqToHom, lunitInv_eqToHom, assoc_eqToHom, assocInv_eqToHom, runit_eqToHom,
  runitInv_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, id_tensorHom_id,
  tensorHom_id_cast p.coev (tensorObj_assoc R L R), tensorHom_id_cast p.coev (unit_tensorObj R),
  tensorHom_id_cast p.coev (tensorObj_unit R), id_tensorHom_cast (unit_tensorObj R) p.ev,
  id_tensorHom_cast (tensorObj_unit R) p.ev, id_tensorHom_cast (tensorObj_assoc R L R) p.ev,
  id_tensorHom_id_tensorHom_eq (R ⊗ L) R p.ev, id_tensorHom_id_tensorHom_eq R (L ⊗ R) p.ev,
  Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id])

/-! ### Proof infrastructure: heterogeneous equality of 2-cells up to casts -/

section HEqCalculus

variable {C : Type u} [Bicategory.{w, v} C]

/-- Composites of 2-cells heterogeneously equal termwise are heterogeneously equal (the endpoints given). -/
private theorem heq_comp {a b : C} {x y z x' y' z' : a ⟶ b} (hx : x = x') (hy : y = y') (hz : z = z')
    {θ₁ : x ⟶ y} {θ₂ : y ⟶ z} {θ₁' : x' ⟶ y'} {θ₂' : y' ⟶ z'} (h₁ : HEq θ₁ θ₁') (h₂ : HEq θ₂ θ₂') :
    HEq (θ₁ ≫ θ₂) (θ₁' ≫ θ₂') := by
  subst hx hy hz; rw [eq_of_heq h₁, eq_of_heq h₂]

/-- A cast in front disappears up to heterogeneous equality. -/
private theorem heq_eqToHom_comp {a b : C} {x x' y : a ⟶ b} (q : x' = x) (θ : x ⟶ y) :
    HEq (eqToHom q ≫ θ) θ := by subst q; simp

/-- A cast behind disappears up to heterogeneous equality. -/
private theorem heq_comp_eqToHom {a b : C} {x y y' : a ⟶ b} (θ : x ⟶ y) (q : y = y') :
    HEq (θ ≫ eqToHom q) θ := by subst q; simp

/-- Casts at both ends disappear up to heterogeneous equality. -/
private theorem heq_conj {a b : C} {x x' y y' : a ⟶ b} (p : x' = x) (q : y = y') (θ : x ⟶ y) :
    HEq (eqToHom p ≫ θ ≫ eqToHom q) θ := by subst p q; simp

/-- Whiskering on the left respects heterogeneous equality (whiskering 1-cells equal). -/
private theorem heq_whiskerLeft {a b c : C} {u u' : a ⟶ b} (hu : u = u') {x y x' y' : b ⟶ c}
    (hx : x = x') (hy : y = y') {θ : x ⟶ y} {θ' : x' ⟶ y'} (h : HEq θ θ') :
    HEq (u ◁ θ) (u' ◁ θ') := by
  subst hu hx hy; rw [eq_of_heq h]

/-- Whiskering on the right respects heterogeneous equality. -/
private theorem heq_whiskerRight {a b c : C} {x y x' y' : a ⟶ b} (hx : x = x') (hy : y = y')
    {θ : x ⟶ y} {θ' : x' ⟶ y'} (h : HEq θ θ') {v v' : b ⟶ c} (hv : v = v') :
    HEq (θ ▷ v) (θ' ▷ v') := by
  subst hx hy hv; rw [eq_of_heq h]

/-- `heq_comp` with the 0-cells allowed to differ. -/
private theorem heq_comp' {a b a' b' : C} (ha : a = a') (hb : b = b') {x y z : a ⟶ b} {x' y' z' : a' ⟶ b'}
    (hx : HEq x x') (hy : HEq y y') (hz : HEq z z') {θ₁ : x ⟶ y} {θ₂ : y ⟶ z} {θ₁' : x' ⟶ y'}
    {θ₂' : y' ⟶ z'} (h₁ : HEq θ₁ θ₁') (h₂ : HEq θ₂ θ₂') : HEq (θ₁ ≫ θ₂) (θ₁' ≫ θ₂') := by
  subst ha hb
  cases eq_of_heq hx; cases eq_of_heq hy; cases eq_of_heq hz
  rw [eq_of_heq h₁, eq_of_heq h₂]

/-- `heq_whiskerLeft` with the 0-cells allowed to differ. -/
private theorem heq_whiskerLeft' {a b c a' b' c' : C} (ha : a = a') (hb : b = b') (hc : c = c')
    {u : a ⟶ b} {u' : a' ⟶ b'} (hu : HEq u u') {x y : b ⟶ c} {x' y' : b' ⟶ c'} (hx : HEq x x')
    (hy : HEq y y') {θ : x ⟶ y} {θ' : x' ⟶ y'} (h : HEq θ θ') : HEq (u ◁ θ) (u' ◁ θ') := by
  subst ha hb hc
  cases eq_of_heq hu; cases eq_of_heq hx; cases eq_of_heq hy
  rw [eq_of_heq h]

/-- `heq_whiskerRight` with the 0-cells allowed to differ. -/
private theorem heq_whiskerRight' {a b c a' b' c' : C} (ha : a = a') (hb : b = b') (hc : c = c')
    {x y : a ⟶ b} {x' y' : a' ⟶ b'} (hx : HEq x x') (hy : HEq y y') {θ : x ⟶ y} {θ' : x' ⟶ y'}
    (h : HEq θ θ') {v : b ⟶ c} {v' : b' ⟶ c'} (hv : HEq v v') : HEq (θ ▷ v) (θ' ▷ v') := by
  subst ha hb hc
  cases eq_of_heq hx; cases eq_of_heq hy; cases eq_of_heq hv
  rw [eq_of_heq h]

/-- Inverses of heterogeneously equal isomorphisms, the 0-cells allowed to differ. -/
private theorem heq_inv' {a b a' b' : C} (ha : a = a') (hb : b = b') {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    (hx : HEq x x') (hy : HEq y y') {A : x ≅ y} {A' : x' ≅ y'} (h : HEq A.hom A'.hom) :
    HEq A.inv A'.inv := by
  subst ha hb
  cases eq_of_heq hx; cases eq_of_heq hy
  rw [Iso.ext (eq_of_heq h)]

/-- The interchange law for two cells acting on disjoint blocks of a 1-cell word, in nested form
(no coherence cells needed): `η` acts on the second factor, `θ` on the fourth. -/
private theorem exchange_nested {a b c d e z : C} (u : a ⟶ b) {f g : b ⟶ c} (η : f ⟶ g) (m : c ⟶ d)
    {h i : d ⟶ e} (θ : h ⟶ i) (v : e ⟶ z) :
    (u ◁ (f ◁ (m ◁ (θ ▷ v)))) ≫ (u ◁ (η ▷ (m ≫ (i ≫ v)))) =
      (u ◁ (η ▷ (m ≫ (h ≫ v)))) ≫ (u ◁ (g ◁ (m ◁ (θ ▷ v)))) := by
  rw [← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]

/-- Congruence for a block `u ◁ (θ ▷ v)`, the 0-cells allowed to differ. -/
private theorem heq_block {a b c d a' b' c' d' : C} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {u : a ⟶ b} {u' : a' ⟶ b'} (hu : HEq u u') {x y : b ⟶ c} {x' y' : b' ⟶ c'} (hx : HEq x x')
    (hy : HEq y y') {θ : x ⟶ y} {θ' : x' ⟶ y'} (h : HEq θ θ') {v : c ⟶ d} {v' : c' ⟶ d'} (hv : HEq v v') :
    HEq (u ◁ (θ ▷ v)) (u' ◁ (θ' ▷ v')) := by
  subst ha hb hc hd
  cases eq_of_heq hu; cases eq_of_heq hx; cases eq_of_heq hy; cases eq_of_heq hv
  rw [eq_of_heq h]

variable [Bicategory.Strict C]

/-- 1-cells equal up to casts along equal 0-cells are heterogeneously equal. -/
private theorem heq_one_cell {a b a' b' : C} (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'}
    (E : f = eqToHom ha ≫ g ≫ eqToHom hb.symm) : HEq f g :=
  (conj_eqToHom_iff_heq f g ha hb).mp E

/-- In a 2-category, nested left whiskerings are one whiskering by the composite, up to casts. -/
private theorem heq_whiskerLeft_whiskerLeft {a b c d : C} (u₁ : a ⟶ b) (u₂ : b ⟶ c) {x y : c ⟶ d}
    (θ : x ⟶ y) : HEq (u₁ ◁ (u₂ ◁ θ)) ((u₁ ≫ u₂) ◁ θ) := by
  simp only [comp_whiskerLeft, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  exact HEq.symm (heq_conj _ _ _)

/-- In a 2-category, nested right whiskerings are one whiskering by the composite, up to casts. -/
private theorem heq_whiskerRight_whiskerRight {a b c d : C} {x y : a ⟶ b} (θ : x ⟶ y) (v₁ : b ⟶ c)
    (v₂ : c ⟶ d) : HEq ((θ ▷ v₁) ▷ v₂) (θ ▷ (v₁ ≫ v₂)) := by
  simp only [whiskerRight_comp, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  exact HEq.symm (heq_conj _ _ _)

/-- In a 2-category, `(u ◁ θ) ▷ v` and `u ◁ (θ ▷ v)` agree up to casts. -/
private theorem heq_whisker_assoc {a b c d : C} (u : a ⟶ b) {x y : b ⟶ c} (θ : x ⟶ y) (v : c ⟶ d) :
    HEq ((u ◁ θ) ▷ v) (u ◁ (θ ▷ v)) := by
  simp only [whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv]
  exact heq_conj _ _ _




/-- Flattening nested whiskerings into one block `U ◁ (θ ▷ V)`: the erasing simp set, then the casts. -/
local macro "flatten_whiskers" : tactic => `(tactic| (
  simp only [comp_whiskerLeft, whisker_assoc, whiskerRight_comp, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]
  first
    | exact HEq.trans (heq_conj _ _ _) (HEq.symm (heq_conj _ _ _))
    | exact HEq.symm (heq_conj _ _ _)
    | exact heq_conj _ _ _))

/-- Flattening, pattern `u₁ ◁ (u₂ ◁ (θ ▷ w))`. -/
private theorem heq_flat₂ {a₀ a₁ a₂ b c : C} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) {x y : a₂ ⟶ b} (θ : x ⟶ y)
    (w : b ⟶ c) : HEq (u₁ ◁ (u₂ ◁ (θ ▷ w))) ((u₁ ≫ u₂) ◁ (θ ▷ w)) := by
  flatten_whiskers

/-- Flattening, pattern `u₁ ◁ (u₂ ◁ (u₃ ◁ (θ ▷ w)))`. -/
private theorem heq_flat₃ {a₀ a₁ a₂ a₃ b c : C} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃) {x y : a₃ ⟶ b}
    (θ : x ⟶ y) (w : b ⟶ c) : HEq (u₁ ◁ (u₂ ◁ (u₃ ◁ (θ ▷ w)))) ((u₁ ≫ (u₂ ≫ u₃)) ◁ (θ ▷ w)) := by
  flatten_whiskers

/-- Flattening, pattern `u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (θ ▷ w)))))`. -/
private theorem heq_flat₅ {a₀ a₁ a₂ a₃ a₄ a₅ b c : C} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃)
    (u₄ : a₃ ⟶ a₄) (u₅ : a₄ ⟶ a₅) {x y : a₅ ⟶ b} (θ : x ⟶ y) (w : b ⟶ c) :
    HEq (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (θ ▷ w)))))) ((u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ u₅)))) ◁ (θ ▷ w)) := by
  flatten_whiskers

/-- Flattening, pattern `u₁ ◁ ((u₂ ◁ (θ ▷ w)) ▷ t)`. -/
private theorem heq_flat_wr₂ {a₀ a₁ a₂ b c d : C} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) {x y : a₂ ⟶ b} (θ : x ⟶ y)
    (w : b ⟶ c) (t : c ⟶ d) : HEq (u₁ ◁ ((u₂ ◁ (θ ▷ w)) ▷ t)) ((u₁ ≫ u₂) ◁ (θ ▷ (w ≫ t))) := by
  flatten_whiskers

/-- Flattening, pattern `u₁ ◁ ((u₂ ◁ (u₃ ◁ (u₄ ◁ (θ ▷ w)))) ▷ t)`. -/
private theorem heq_flat_wr₄ {a₀ a₁ a₂ a₃ a₄ b c d : C} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃)
    (u₄ : a₃ ⟶ a₄) {x y : a₄ ⟶ b} (θ : x ⟶ y) (w : b ⟶ c) (t : c ⟶ d) :
    HEq (u₁ ◁ ((u₂ ◁ (u₃ ◁ (u₄ ◁ (θ ▷ w)))) ▷ t)) ((u₁ ≫ (u₂ ≫ (u₃ ≫ u₄))) ◁ (θ ▷ (w ≫ t))) := by
  flatten_whiskers

/-- Flattening, pattern `u₁ ◁ (u₂ ◁ (u₃ ◁ ((u₄ ◁ (θ ▷ w)) ▷ t)))`. -/
private theorem heq_flat_mid₄ {a₀ a₁ a₂ a₃ a₄ b c d : C} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃)
    (u₄ : a₃ ⟶ a₄) {x y : a₄ ⟶ b} (θ : x ⟶ y) (w : b ⟶ c) (t : c ⟶ d) :
    HEq (u₁ ◁ (u₂ ◁ (u₃ ◁ ((u₄ ◁ (θ ▷ w)) ▷ t)))) ((u₁ ≫ (u₂ ≫ (u₃ ≫ u₄))) ◁ (θ ▷ (w ≫ t))) := by
  flatten_whiskers

/-- Flattening, pattern `u₁ ◁ (u₂ ◁ (u₃ ◁ ((u₄ ◁ (u₅ ◁ (u₆ ◁ (θ ▷ w)))) ▷ t)))`. -/
private theorem heq_flat_mid₆ {a₀ a₁ a₂ a₃ a₄ a₅ a₆ b c d : C} (u₁ : a₀ ⟶ a₁) (u₂ : a₁ ⟶ a₂) (u₃ : a₂ ⟶ a₃)
    (u₄ : a₃ ⟶ a₄) (u₅ : a₄ ⟶ a₅) (u₆ : a₅ ⟶ a₆) {x y : a₆ ⟶ b} (θ : x ⟶ y) (w : b ⟶ c) (t : c ⟶ d) :
    HEq (u₁ ◁ (u₂ ◁ (u₃ ◁ ((u₄ ◁ (u₅ ◁ (u₆ ◁ (θ ▷ w)))) ▷ t))))
      ((u₁ ≫ (u₂ ≫ (u₃ ≫ (u₄ ≫ (u₅ ≫ u₆))))) ◁ (θ ▷ (w ≫ t))) := by
  flatten_whiskers

end HEqCalculus

/-- Inverses of heterogeneously equal isomorphisms are heterogeneously equal. -/
private theorem heq_inv {C : Type u} [Bicategory.{w, v} C] {a b : C} {x y x' y' : a ⟶ b} (hx : x = x')
    (hy : y = y') {A : x ≅ y} {A' : x' ≅ y'} (h : HEq A.hom A'.hom) : HEq A.inv A'.inv := by
  subst hx hy; rw [Iso.ext (eq_of_heq h)]

section Interchangers

omit [IsGrayMonoid B] in
/-- `Σ_{f,k}` for equal `f`: heterogeneously equal. -/
private theorem heq_interchanger_left {X X' Y Y' : B} {f f' : X ⟶ X'} (h : f = f') (k : Y ⟶ Y') :
    HEq (interchanger f k).inv (interchanger f' k).inv := by subst h; rfl

omit [IsGrayMonoid B] in
/-- `Σ_{f,k}` for equal `k`: heterogeneously equal. -/
private theorem heq_interchanger_right {X X' Y Y' : B} (f : X ⟶ X') {k k' : Y ⟶ Y'} (h : k = k') :
    HEq (interchanger f k).inv (interchanger f k').inv := by subst h; rfl

/-- (GM3) `Σ_{cast,k}` is a cast. -/
private theorem interchanger_eqToHom_left_inv {X X' Y Y' : B} (h : X = X') (k : Y ⟶ Y')
    (p : (𝟙 X ⊗ₘ k) ≫ (eqToHom h ⊗ₘ 𝟙 Y') = (eqToHom h ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) :
    (interchanger (eqToHom h) k).inv = eqToHom p := by
  subst h
  have hA : interchanger (𝟙 X) k = eqToIso p.symm := Iso.ext (interchanger_id_left_hom X k p.symm)
  exact (congrArg Iso.inv hA).trans (eqToIso.inv _)

/-- (GM3) `Σ_{f,cast}` is a cast. -/
private theorem interchanger_eqToHom_right_inv {X X' Y Y' : B} (f : X ⟶ X') (h : Y = Y')
    (p : (𝟙 X ⊗ₘ eqToHom h) ≫ (f ⊗ₘ 𝟙 Y') = (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ eqToHom h)) :
    (interchanger f (eqToHom h)).inv = eqToHom p := by
  subst h
  have hA : interchanger f (𝟙 Y) = eqToIso p.symm := Iso.ext (interchanger_id_right_hom f Y p.symm)
  exact (congrArg Iso.inv hA).trans (eqToIso.inv _)

/-- The inverse of an isomorphism whose `hom` is a cast-conjugated pasting `u ◁ B ; C ▷ v`. -/
private theorem inv_of_hom_eq_conj {C : Type u} [Bicategory.{w, v} C] {a b₁ b₂ c : C} {x y : a ⟶ c}
    (A : x ≅ y) (u : a ⟶ b₁) {s t : b₁ ⟶ c} (Bi : s ≅ t) {s' t' : a ⟶ b₂} (Ci : s' ≅ t') (v : b₂ ⟶ c)
    (p₁ : x = u ≫ s) (p₂ : u ≫ t = s' ≫ v) (p₃ : t' ≫ v = y)
    (h : A.hom = eqToHom p₁ ≫ u ◁ Bi.hom ≫ eqToHom p₂ ≫ Ci.hom ▷ v ≫ eqToHom p₃) :
    A.inv = eqToHom p₃.symm ≫ Ci.inv ▷ v ≫ eqToHom p₂.symm ≫ u ◁ Bi.inv ≫ eqToHom p₁.symm := by
  apply Iso.inv_ext
  rw [h]
  simp

/-- The inverse of an isomorphism whose `hom` is a cast-conjugated pasting `C ▷ v ; u ◁ B`. -/
private theorem inv_of_hom_eq_conj' {C : Type u} [Bicategory.{w, v} C] {a b₁ b₂ c : C} {x y : a ⟶ c}
    (A : x ≅ y) {s' t' : a ⟶ b₂} (Ci : s' ≅ t') (v : b₂ ⟶ c) (u : a ⟶ b₁) {s t : b₁ ⟶ c} (Bi : s ≅ t)
    (p₁ : x = s' ≫ v) (p₂ : t' ≫ v = u ≫ s) (p₃ : u ≫ t = y)
    (h : A.hom = eqToHom p₁ ≫ Ci.hom ▷ v ≫ eqToHom p₂ ≫ u ◁ Bi.hom ≫ eqToHom p₃) :
    A.inv = eqToHom p₃.symm ≫ u ◁ Bi.inv ≫ eqToHom p₂.symm ≫ Ci.inv ▷ v ≫ eqToHom p₁.symm := by
  apply Iso.inv_ext
  rw [h]
  simp

/-- The coherence isomorphisms `⊗𝟙` of `⊗≫` in the 2-category `B` are casts: the erasing simp set. -/
local macro "gray_coherence" : tactic => `(tactic| simp only [bicategoricalComp,
  BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.whiskerLeft_iso,
  BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.left_iso,
  BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso,
  Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
  Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso,
  Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight,
  Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
  eqToHom_refl, Category.id_comp, Category.comp_id])

/-- (GM2) (i) with the coherence isomorphisms of the 2-category written as casts. -/
private theorem interchanger_comp_left_cast {X X' X'' Y Y' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (k : Y ⟶ Y')
    (p₁ : ((f ≫ f') ⊗ₘ 𝟙 Y) ≫ (𝟙 X'' ⊗ₘ k) = (f ⊗ₘ 𝟙 Y) ≫ ((f' ⊗ₘ 𝟙 Y) ≫ (𝟙 X'' ⊗ₘ k)))
    (p₂ : (f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ (f' ⊗ₘ 𝟙 Y')) = ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ (f' ⊗ₘ 𝟙 Y'))
    (p₃ : ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ≫ (f' ⊗ₘ 𝟙 Y') = (𝟙 X ⊗ₘ k) ≫ ((f ≫ f') ⊗ₘ 𝟙 Y')) :
    (interchanger (f ≫ f') k).hom =
      eqToHom p₁ ≫ (f ⊗ₘ 𝟙 Y) ◁ (interchanger f' k).hom ≫ eqToHom p₂ ≫
        (interchanger f k).hom ▷ (f' ⊗ₘ 𝟙 Y') ≫ eqToHom p₃ := by
  rw [interchanger_comp_left]
  gray_coherence

/-- (GM2) (ii) with the coherence isomorphisms of the 2-category written as casts. -/
private theorem interchanger_comp_right_cast {X X' Y Y' Y'' : B} (f : X ⟶ X') (k : Y ⟶ Y') (k' : Y' ⟶ Y'')
    (p₁ : (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ (k ≫ k')) = ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ (𝟙 X' ⊗ₘ k'))
    (p₂ : ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ≫ (𝟙 X' ⊗ₘ k') = (𝟙 X ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 Y') ≫ (𝟙 X' ⊗ₘ k')))
    (p₃ : (𝟙 X ⊗ₘ k) ≫ ((𝟙 X ⊗ₘ k') ≫ (f ⊗ₘ 𝟙 Y'')) = (𝟙 X ⊗ₘ (k ≫ k')) ≫ (f ⊗ₘ 𝟙 Y'')) :
    (interchanger f (k ≫ k')).hom =
      eqToHom p₁ ≫ (interchanger f k).hom ▷ (𝟙 X' ⊗ₘ k') ≫ eqToHom p₂ ≫
        (𝟙 X ⊗ₘ k) ◁ (interchanger f k').hom ≫ eqToHom p₃ := by
  rw [interchanger_comp_right]
  gray_coherence

/-- (GM2) (i) for the inverses. -/
private theorem interchanger_comp_left_inv {X X' X'' Y Y' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (k : Y ⟶ Y')
    (p₁ : ((f ≫ f') ⊗ₘ 𝟙 Y) ≫ (𝟙 X'' ⊗ₘ k) = (f ⊗ₘ 𝟙 Y) ≫ ((f' ⊗ₘ 𝟙 Y) ≫ (𝟙 X'' ⊗ₘ k)))
    (p₂ : (f ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ k) ≫ (f' ⊗ₘ 𝟙 Y')) = ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ (f' ⊗ₘ 𝟙 Y'))
    (p₃ : ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ≫ (f' ⊗ₘ 𝟙 Y') = (𝟙 X ⊗ₘ k) ≫ ((f ≫ f') ⊗ₘ 𝟙 Y')) :
    (interchanger (f ≫ f') k).inv =
      eqToHom p₃.symm ≫ (interchanger f k).inv ▷ (f' ⊗ₘ 𝟙 Y') ≫ eqToHom p₂.symm ≫
        (f ⊗ₘ 𝟙 Y) ◁ (interchanger f' k).inv ≫ eqToHom p₁.symm :=
  inv_of_hom_eq_conj (interchanger (f ≫ f') k) (f ⊗ₘ 𝟙 Y) (interchanger f' k) (interchanger f k)
    (f' ⊗ₘ 𝟙 Y') p₁ p₂ p₃ (interchanger_comp_left_cast f f' k p₁ p₂ p₃)

/-- (GM2) (ii) for the inverses. -/
private theorem interchanger_comp_right_inv {X X' Y Y' Y'' : B} (f : X ⟶ X') (k : Y ⟶ Y') (k' : Y' ⟶ Y'')
    (p₁ : (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ (k ≫ k')) = ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k)) ≫ (𝟙 X' ⊗ₘ k'))
    (p₂ : ((𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')) ≫ (𝟙 X' ⊗ₘ k') = (𝟙 X ⊗ₘ k) ≫ ((f ⊗ₘ 𝟙 Y') ≫ (𝟙 X' ⊗ₘ k')))
    (p₃ : (𝟙 X ⊗ₘ k) ≫ ((𝟙 X ⊗ₘ k') ≫ (f ⊗ₘ 𝟙 Y'')) = (𝟙 X ⊗ₘ (k ≫ k')) ≫ (f ⊗ₘ 𝟙 Y'')) :
    (interchanger f (k ≫ k')).inv =
      eqToHom p₃.symm ≫ (𝟙 X ⊗ₘ k) ◁ (interchanger f k').inv ≫ eqToHom p₂.symm ≫
        (interchanger f k).inv ▷ (𝟙 X' ⊗ₘ k') ≫ eqToHom p₁.symm :=
  inv_of_hom_eq_conj' (interchanger f (k ≫ k')) (interchanger f k) (𝟙 X' ⊗ₘ k') (𝟙 X ⊗ₘ k)
    (interchanger f k') p₁ p₂ p₃ (interchanger_comp_right_cast f k k' p₁ p₂ p₃)

/-- The commutation a cast 1-cell `f` satisfies with any `U_X ⊗ k`. -/
private theorem cast_comm {X X' Y Y' : B} {f : X ⟶ X'} (h : X = X') (hf : f = eqToHom h) (k : Y ⟶ Y') :
    (𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y') = (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k) := by
  subst hf; subst h; simp

/-- The commutation a cast 1-cell `k` satisfies with any `f ⊗ U_Y`. -/
private theorem cast_comm' {X X' Y Y' : B} (f : X ⟶ X') {k : Y ⟶ Y'} (h : Y = Y') (hk : k = eqToHom h) :
    (𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y') = (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k) := by
  subst hk; subst h; simp

/-- (GM3) `Σ_{f,k}` for a 1-cell `f` that is a cast is a cast. -/
private theorem interchanger_cast_left_inv {X X' Y Y' : B} {f : X ⟶ X'} (h : X = X') (hf : f = eqToHom h)
    (k : Y ⟶ Y') : (interchanger f k).inv = eqToHom (cast_comm h hf k) := by
  subst hf; exact interchanger_eqToHom_left_inv h k _

/-- (GM3) `Σ_{f,k}` for a 1-cell `k` that is a cast is a cast. -/
private theorem interchanger_cast_right_inv {X X' Y Y' : B} (f : X ⟶ X') {k : Y ⟶ Y'} (h : Y = Y')
    (hk : k = eqToHom h) : (interchanger f k).inv = eqToHom (cast_comm' f h hk) := by
  subst hk; exact interchanger_eqToHom_right_inv f h _

/-- A cast-conjugated composite of two blocks with a middle cast. -/
private theorem heq_conj₂ {C : Type u} [Bicategory.{w, v} C] {a b : C} {x x' y₁ y₂ z z' : a ⟶ b}
    (p : x' = x) (A : x ⟶ y₁) (q : y₁ = y₂) (Bc : y₂ ⟶ z) (r : z = z') :
    HEq (eqToHom p ≫ A ≫ eqToHom q ≫ Bc ≫ eqToHom r) (A ≫ eqToHom q ≫ Bc) := by
  subst p r; simp

end Interchangers

section Decompositions


/-- Step 1 of the node: `Σ_{g,e}⁻¹ = (Σ_{S,e}⁻¹ ▷ E₁) ; ((S ⊗ LR) ◁ Σ_{E₁,e}⁻¹)` up to casts, by (GM2) (i) along
the five factors of `g` and (GM3) for the three cast factors `l•_R`, `a`, `r_R`. -/
private theorem heq_sigmaGE_inv
    (q : (lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ≫
          ((((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 ((R ⊗ L) ⊗ R) ⊗ₘ p.ev)) ≫
            ((assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R)) ⊗ₘ 𝟙 (unitObj B))) =
        (lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ≫ (((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 (L ⊗ R)) ≫ ((assoc R L R ⊗ₘ 𝟙 (L ⊗ R)) ≫
          (((𝟙 (R ⊗ (L ⊗ R)) ⊗ₘ p.ev) ≫ ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 (unitObj B))) ≫
            (runit R ⊗ₘ 𝟙 (unitObj B)))))) :
    HEq (interchanger (triangleOneCell p.coev p.ev) p.ev).inv
      (((lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ◁ ((interchanger (p.coev ⊗ₘ 𝟙 R) p.ev).inv ▷
          ((assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R)) ⊗ₘ 𝟙 (unitObj B)))) ≫ eqToHom q ≫
        ((lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ◁ (((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 (L ⊗ R)) ◁ ((assoc R L R ⊗ₘ 𝟙 (L ⊗ R)) ◁
          ((interchanger (𝟙 R ⊗ₘ p.ev) p.ev).inv ▷ (runit R ⊗ₘ 𝟙 (unitObj B))))))) := by
  dsimp only [triangleOneCell]
  rw [interchanger_comp_left_inv (lunitInv R)
        ((p.coev ⊗ₘ 𝟙 R) ≫ (assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R))) p.ev
        (by simp only [comp_tensorHom_id, Category.assoc]) (Category.assoc _ _ _).symm
        (by simp only [comp_tensorHom_id, Category.assoc]),
    interchanger_comp_left_inv (p.coev ⊗ₘ 𝟙 R) (assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R)) p.ev
        (by simp only [comp_tensorHom_id, Category.assoc]) (Category.assoc _ _ _).symm
        (by simp only [comp_tensorHom_id, Category.assoc]),
    interchanger_comp_left_inv (assoc R L R) ((𝟙 R ⊗ₘ p.ev) ≫ runit R) p.ev
        (by simp only [comp_tensorHom_id, Category.assoc]) (Category.assoc _ _ _).symm
        (by simp only [comp_tensorHom_id, Category.assoc]),
    interchanger_comp_left_inv (𝟙 R ⊗ₘ p.ev) (runit R) p.ev
        (by simp only [comp_tensorHom_id, Category.assoc]) (Category.assoc _ _ _).symm
        (by simp only [comp_tensorHom_id, Category.assoc]),
    interchanger_cast_left_inv _ (lunitInv_eqToHom R) p.ev,
    interchanger_cast_left_inv _ (assoc_eqToHom R L R) p.ev,
    interchanger_cast_left_inv _ (runit_eqToHom R) p.ev]
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  exact heq_conj₂ _ _ _ _ _

/-- Step 2 of the node: `Σ_{c,g}⁻¹ = (S ◁ Σ_{c,E₁}⁻¹) ; (Σ_{c,S}⁻¹ ▷ (RL ⊗ E₁))` up to casts, by (GM2) (ii) along the
five factors of `g` and (GM3) for the three cast factors. -/
private theorem heq_sigmaCG_inv
    (q : (𝟙 (unitObj B) ⊗ₘ lunitInv R) ≫ ((𝟙 (unitObj B) ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫
          ((𝟙 (unitObj B) ⊗ₘ assoc R L R) ≫
            (((p.coev ⊗ₘ 𝟙 (R ⊗ (L ⊗ R))) ≫ (𝟙 (R ⊗ L) ⊗ₘ (𝟙 R ⊗ₘ p.ev))) ≫ (𝟙 (R ⊗ L) ⊗ₘ runit R)))) =
        (𝟙 (unitObj B) ⊗ₘ lunitInv R) ≫
          (((𝟙 (unitObj B) ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (p.coev ⊗ₘ 𝟙 ((R ⊗ L) ⊗ R))) ≫
            (𝟙 (R ⊗ L) ⊗ₘ (assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R))))) :
    HEq (sigmaCG p).inv
      (((𝟙 (unitObj B) ⊗ₘ lunitInv R) ◁ ((𝟙 (unitObj B) ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ◁
          ((𝟙 (unitObj B) ⊗ₘ assoc R L R) ◁
            ((interchanger p.coev (𝟙 R ⊗ₘ p.ev)).inv ▷ (𝟙 (R ⊗ L) ⊗ₘ runit R))))) ≫ eqToHom q ≫
        ((𝟙 (unitObj B) ⊗ₘ lunitInv R) ◁ ((interchanger p.coev (p.coev ⊗ₘ 𝟙 R)).inv ▷
          (𝟙 (R ⊗ L) ⊗ₘ (assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R)))))) := by
  dsimp only [sigmaCG, triangleOneCell]
  rw [interchanger_comp_right_inv p.coev (lunitInv R)
        ((p.coev ⊗ₘ 𝟙 R) ≫ (assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R)))
        (by simp only [id_tensorHom_comp, Category.assoc]) (Category.assoc _ _ _)
        (by simp only [id_tensorHom_comp, Category.assoc]),
    interchanger_comp_right_inv p.coev (p.coev ⊗ₘ 𝟙 R) (assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R))
        (by simp only [id_tensorHom_comp, Category.assoc]) (Category.assoc _ _ _)
        (by simp only [id_tensorHom_comp, Category.assoc]),
    interchanger_comp_right_inv p.coev (assoc R L R) ((𝟙 R ⊗ₘ p.ev) ≫ runit R)
        (by simp only [id_tensorHom_comp, Category.assoc]) (Category.assoc _ _ _)
        (by simp only [id_tensorHom_comp, Category.assoc]),
    interchanger_comp_right_inv p.coev (𝟙 R ⊗ₘ p.ev) (runit R)
        (by simp only [id_tensorHom_comp, Category.assoc]) (Category.assoc _ _ _)
        (by simp only [id_tensorHom_comp, Category.assoc]),
    interchanger_cast_right_inv p.coev _ (lunitInv_eqToHom R),
    interchanger_cast_right_inv p.coev _ (assoc_eqToHom R L R),
    interchanger_cast_right_inv p.coev _ (runit_eqToHom R)]
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]
  exact heq_conj₂ _ _ _ _ _

end Decompositions

section GM4

/-- Step 3 (a): `Σ_{S,e}⁻¹ = Σ_{c⊗R,e}⁻¹ ≈ Σ_{c,R⊗e}⁻¹ = Σ_{c,E₁}⁻¹` ((GM4) (iii),
`interchanger_tensorHom_id_id_tensorHom_heq`, for the inverses). -/
private theorem heq_gm4_iii :
    HEq (interchanger (p.coev ⊗ₘ 𝟙 R) p.ev).inv (interchanger p.coev (𝟙 R ⊗ₘ p.ev)).inv :=
  heq_inv' (A := interchanger (p.coev ⊗ₘ 𝟙 R) p.ev) (A' := interchanger p.coev (𝟙 R ⊗ₘ p.ev))
    (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _)
    (heq_one_cell (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _) (by
      rw [id_tensorHom_id_tensorHom_eq (R ⊗ L) R p.ev, tensorHom_id_id_assoc]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]))
    (heq_one_cell (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _) (by
      rw [id_tensorHom_cast (unit_tensorObj R) p.ev, tensorHom_id_cast p.coev (tensorObj_unit R)]
      simp only [tensorHom_id, id_tensorHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]))
    (interchanger_tensorHom_id_id_tensorHom_heq p.coev R p.ev)

/-- Step 3 (b): `(R ⊗ Σ_{e,e})⁻¹ ≈ Σ_{R⊗e,e}⁻¹ = Σ_{E₁,e}⁻¹` ((GM4) (ii), `id_tensorHom_interchanger_heq`, for the
inverses; `R ⊗ Σ_{e,e}` is `⊗.map₂ (𝟙 ×ₘ Σ_{e,e})`). -/
private theorem heq_gm4_ii :
    HEq ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (interchanger p.ev p.ev).inv :
          (𝟙 R ×ₘ ((𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B)))) ⟶
            (𝟙 R ×ₘ ((p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev)))))
      (interchanger (𝟙 R ⊗ₘ p.ev) p.ev).inv := by
  have hx : HEq (𝟙 R ⊗ₘ ((p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev)))
      (((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (R ⊗ unitObj B) ⊗ₘ p.ev)) :=
    heq_one_cell (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm (by
      rw [id_tensorHom_cast (tensorObj_unit R) p.ev]
      simp only [id_tensorHom_comp, id_tensorHom, tensorHom_assoc, id_tensorHom_eqToHom, Category.assoc,
        eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  have hy : HEq (𝟙 R ⊗ₘ ((𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B))))
      ((𝟙 (R ⊗ (L ⊗ R)) ⊗ₘ p.ev) ≫ ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 (unitObj B))) :=
    heq_one_cell (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm (by
      simp only [id_tensorHom_comp]
      rw [id_tensorHom_id_tensorHom_eq R (L ⊗ R) p.ev]
      simp only [tensorHom_id, id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans,
        eqToHom_trans_assoc])
  exact heq_inv' (A := (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 R)) (interchanger p.ev p.ev)))
    (A' := interchanger (𝟙 R ⊗ₘ p.ev) p.ev) (tensorObj_assoc _ _ _).symm (tensorObj_assoc _ _ _).symm hx hy
    (id_tensorHom_interchanger_heq R p.ev p.ev)

end GM4

section Assembly

/-- The source of `Σ_{g,e}⁻¹` equals the source of its step-1 decomposition. -/
private theorem src_sigmaGE_eq :
    (𝟙 R ⊗ₘ p.ev) ≫ (triangleOneCell p.coev p.ev ⊗ₘ 𝟙 (unitObj B)) =
      (lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ≫ (((𝟙 (unitObj B ⊗ R) ⊗ₘ p.ev) ≫ ((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 (unitObj B))) ≫
        ((assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R)) ⊗ₘ 𝟙 (unitObj B))) := by
  rw [id_tensorHom_cast (unit_tensorObj R) p.ev]
  simp only [triangleOneCell, comp_tensorHom_id, tensorHom_id, lunitInv_eqToHom, assoc_eqToHom,
    runit_eqToHom, eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- The target of `Σ_{g,e}⁻¹` equals the target of its step-1 decomposition. -/
private theorem tgt_sigmaGE_eq :
    (triangleOneCell p.coev p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 R ⊗ₘ p.ev) =
      (lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ≫ (((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 (L ⊗ R)) ≫ ((assoc R L R ⊗ₘ 𝟙 (L ⊗ R)) ≫
        ((((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (R ⊗ unitObj B) ⊗ₘ p.ev)) ≫ (runit R ⊗ₘ 𝟙 (unitObj B))))) := by
  rw [id_tensorHom_cast (tensorObj_unit R) p.ev]
  simp only [triangleOneCell, comp_tensorHom_id, lunitInv_eqToHom, assoc_eqToHom, runit_eqToHom,
    eqToHom_tensorHom_id, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- The middle cast of the step-1 decomposition. -/
private theorem mid_sigmaGE_eq :
    (lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ≫ ((((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 ((R ⊗ L) ⊗ R) ⊗ₘ p.ev)) ≫
        ((assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R)) ⊗ₘ 𝟙 (unitObj B))) =
      (lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ≫ (((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 (L ⊗ R)) ≫ ((assoc R L R ⊗ₘ 𝟙 (L ⊗ R)) ≫
        (((𝟙 (R ⊗ (L ⊗ R)) ⊗ₘ p.ev) ≫ ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 (unitObj B))) ≫ (runit R ⊗ₘ 𝟙 (unitObj B))))) := by
  rw [id_tensorHom_cast (tensorObj_assoc R L R) p.ev]
  simp only [comp_tensorHom_id, tensorHom_id, assoc_eqToHom, runit_eqToHom, eqToHom_tensorHom_id,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]

/-- `K_L` in normal form: the `Σ_{S,e}⁻¹`-block, the `Σ_{E₁,e}⁻¹`-block and `sigmaCellL`, with casts between
(steps 1 and 4 of the node, before the (GM4) identifications). -/
private theorem heq_kL
    (q₁ : lunitInv R ≫ (sWord p ≫ (assoc R L R ≫ (((lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ≫
            ((((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 ((R ⊗ L) ⊗ R) ⊗ₘ p.ev)) ≫
              ((assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R)) ⊗ₘ 𝟙 (unitObj B)))) ≫ runit R))) =
          lunitInv R ≫ (sWord p ≫ (assoc R L R ≫ (((lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ≫
            (((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 (L ⊗ R)) ≫ ((assoc R L R ⊗ₘ 𝟙 (L ⊗ R)) ≫
              (((𝟙 (R ⊗ (L ⊗ R)) ⊗ₘ p.ev) ≫ ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 (unitObj B))) ≫
                (runit R ⊗ₘ 𝟙 (unitObj B)))))) ≫ runit R))))
    (q₂ : lunitInv R ≫ (sWord p ≫ (assoc R L R ≫ (((lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ≫
            (((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 (L ⊗ R)) ≫ ((assoc R L R ⊗ₘ 𝟙 (L ⊗ R)) ≫
              ((((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (R ⊗ unitObj B) ⊗ₘ p.ev)) ≫
                (runit R ⊗ₘ 𝟙 (unitObj B)))))) ≫ runit R))) = phiSplit p) :
    HEq (kL p)
      (((lunitInv R ◁ (sWord p ◁ (assoc R L R ◁ (((lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ◁
          ((interchanger (p.coev ⊗ₘ 𝟙 R) p.ev).inv ▷
            ((assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R)) ⊗ₘ 𝟙 (unitObj B)))) ▷ runit R)))) ≫
        eqToHom q₁ ≫
        (lunitInv R ◁ (sWord p ◁ (assoc R L R ◁ (((lunitInv R ⊗ₘ 𝟙 (L ⊗ R)) ◁
          (((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 (L ⊗ R)) ◁ ((assoc R L R ⊗ₘ 𝟙 (L ⊗ R)) ◁
            ((interchanger (𝟙 R ⊗ₘ p.ev) p.ev).inv ▷ (runit R ⊗ₘ 𝟙 (unitObj B)))))) ▷ runit R))))) ≫
        eqToHom q₂ ≫ sigmaCellL p) := by
  unfold kL
  refine HEq.trans (heq_conj₂ _ _ _ _ _) ?_
  refine heq_comp
    (congrArg (fun w => lunitInv R ≫ (sWord p ≫ (assoc R L R ≫ (w ≫ runit R)))) (src_sigmaGE_eq p))
    (congrArg (fun w => lunitInv R ≫ (sWord p ≫ (assoc R L R ≫ (w ≫ runit R)))) (tgt_sigmaGE_eq p)) rfl ?_
    (HEq.trans (heq_eqToHom_comp _ _) (heq_eqToHom_comp _ _).symm)
  refine HEq.trans
    (heq_whiskerLeft rfl
      (congrArg (fun w => sWord p ≫ (assoc R L R ≫ (w ≫ runit R))) (src_sigmaGE_eq p))
      (congrArg (fun w => sWord p ≫ (assoc R L R ≫ (w ≫ runit R))) (tgt_sigmaGE_eq p))
      (heq_whiskerLeft rfl
        (congrArg (fun w => assoc R L R ≫ (w ≫ runit R)) (src_sigmaGE_eq p))
        (congrArg (fun w => assoc R L R ≫ (w ≫ runit R)) (tgt_sigmaGE_eq p))
        (heq_whiskerLeft rfl
          (congrArg (fun w => w ≫ runit R) (src_sigmaGE_eq p))
          (congrArg (fun w => w ≫ runit R) (tgt_sigmaGE_eq p))
          (heq_whiskerRight (src_sigmaGE_eq p) (tgt_sigmaGE_eq p)
            (heq_sigmaGE_inv p (mid_sigmaGE_eq p)) rfl)))) ?_
  simp only [comp_whiskerRight, whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom]
  exact HEq.rfl

/-- The source of `Σ_{c,g}⁻¹` equals the source of its step-2 decomposition. -/
private theorem src_sigmaCG_eq :
    (𝟙 (unitObj B) ⊗ₘ triangleOneCell p.coev p.ev) ≫ (p.coev ⊗ₘ 𝟙 R) =
      (𝟙 (unitObj B) ⊗ₘ lunitInv R) ≫ ((𝟙 (unitObj B) ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc R L R) ≫
        (((𝟙 (unitObj B) ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ unitObj B))) ≫ (𝟙 (R ⊗ L) ⊗ₘ runit R)))) := by
  rw [tensorHom_id_cast p.coev (tensorObj_unit R)]
  simp only [triangleOneCell, id_tensorHom_comp, id_tensorHom, lunitInv_eqToHom, assoc_eqToHom, runit_eqToHom,
    id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]

/-- The target of `Σ_{c,g}⁻¹` equals the target of its step-2 decomposition. -/
private theorem tgt_sigmaCG_eq :
    (p.coev ⊗ₘ 𝟙 R) ≫ (𝟙 (R ⊗ L) ⊗ₘ triangleOneCell p.coev p.ev) =
      (𝟙 (unitObj B) ⊗ₘ lunitInv R) ≫ (((p.coev ⊗ₘ 𝟙 (unitObj B ⊗ R)) ≫ (𝟙 (R ⊗ L) ⊗ₘ (p.coev ⊗ₘ 𝟙 R))) ≫
        (𝟙 (R ⊗ L) ⊗ₘ (assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R)))) := by
  rw [tensorHom_id_cast p.coev (unit_tensorObj R)]
  simp only [triangleOneCell, id_tensorHom_comp, lunitInv_eqToHom, assoc_eqToHom, runit_eqToHom,
    id_tensorHom_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The middle cast of the step-2 decomposition. -/
private theorem mid_sigmaCG_eq :
    (𝟙 (unitObj B) ⊗ₘ lunitInv R) ≫ ((𝟙 (unitObj B) ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ ((𝟙 (unitObj B) ⊗ₘ assoc R L R) ≫
        (((p.coev ⊗ₘ 𝟙 (R ⊗ (L ⊗ R))) ≫ (𝟙 (R ⊗ L) ⊗ₘ (𝟙 R ⊗ₘ p.ev))) ≫ (𝟙 (R ⊗ L) ⊗ₘ runit R)))) =
      (𝟙 (unitObj B) ⊗ₘ lunitInv R) ≫ (((𝟙 (unitObj B) ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (p.coev ⊗ₘ 𝟙 ((R ⊗ L) ⊗ R))) ≫
        (𝟙 (R ⊗ L) ⊗ₘ (assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R)))) := by
  rw [tensorHom_id_cast p.coev (tensorObj_assoc R L R)]
  simp only [id_tensorHom_comp, assoc_eqToHom, runit_eqToHom, id_tensorHom_eqToHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- `K_R` in normal form: the `Σ_{c,E₁}⁻¹`-block, the `Σ_{c,S}⁻¹`-block and `sigmaCell`, with casts between
(steps 2 and 5 of the node). -/
private theorem heq_kR
    (q₁ : lunitInv R ≫ (((𝟙 (unitObj B) ⊗ₘ lunitInv R) ≫ ((𝟙 (unitObj B) ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫
            ((𝟙 (unitObj B) ⊗ₘ assoc R L R) ≫
              (((p.coev ⊗ₘ 𝟙 (R ⊗ (L ⊗ R))) ≫ (𝟙 (R ⊗ L) ⊗ₘ (𝟙 R ⊗ₘ p.ev))) ≫ (𝟙 (R ⊗ L) ⊗ₘ runit R))))) ≫
          tailWord p) =
        lunitInv R ≫ (((𝟙 (unitObj B) ⊗ₘ lunitInv R) ≫
            (((𝟙 (unitObj B) ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (p.coev ⊗ₘ 𝟙 ((R ⊗ L) ⊗ R))) ≫
              (𝟙 (R ⊗ L) ⊗ₘ (assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R))))) ≫ tailWord p))
    (q₂ : lunitInv R ≫ (((𝟙 (unitObj B) ⊗ₘ lunitInv R) ≫
            (((p.coev ⊗ₘ 𝟙 (unitObj B ⊗ R)) ≫ (𝟙 (R ⊗ L) ⊗ₘ (p.coev ⊗ₘ 𝟙 R))) ≫
              (𝟙 (R ⊗ L) ⊗ₘ (assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R))))) ≫ tailWord p) = psiSplit p) :
    HEq (kR p)
      (((lunitInv R ◁ (((𝟙 (unitObj B) ⊗ₘ lunitInv R) ◁ ((𝟙 (unitObj B) ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ◁
          ((𝟙 (unitObj B) ⊗ₘ assoc R L R) ◁
            ((interchanger p.coev (𝟙 R ⊗ₘ p.ev)).inv ▷ (𝟙 (R ⊗ L) ⊗ₘ runit R))))) ▷ tailWord p)) ≫
        eqToHom q₁ ≫
        (lunitInv R ◁ (((𝟙 (unitObj B) ⊗ₘ lunitInv R) ◁ ((interchanger p.coev (p.coev ⊗ₘ 𝟙 R)).inv ▷
          (𝟙 (R ⊗ L) ⊗ₘ (assoc R L R ≫ ((𝟙 R ⊗ₘ p.ev) ≫ runit R))))) ▷ tailWord p))) ≫
        eqToHom q₂ ≫ sigmaCell p) := by
  unfold kR
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, whiskerLeft_eqToHom, eqToHom_trans_assoc]
  refine HEq.trans (heq_eqToHom_comp _ _) ?_
  refine heq_comp (congrArg (fun w => lunitInv R ≫ (w ≫ tailWord p)) (src_sigmaCG_eq p))
    (congrArg (fun w => lunitInv R ≫ (w ≫ tailWord p)) (tgt_sigmaCG_eq p)) rfl ?_
    (HEq.trans (heq_eqToHom_comp _ _) (heq_eqToHom_comp _ _).symm)
  refine HEq.trans
    (heq_whiskerLeft rfl (congrArg (fun w => w ≫ tailWord p) (src_sigmaCG_eq p))
      (congrArg (fun w => w ≫ tailWord p) (tgt_sigmaCG_eq p))
      (heq_whiskerRight (src_sigmaCG_eq p) (tgt_sigmaCG_eq p) (heq_sigmaCG_inv p (mid_sigmaCG_eq p)) rfl)) ?_
  simp only [comp_whiskerRight, whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom]
  exact HEq.rfl


private abbrev exTheta :
    𝟙 R ⊗ₘ ((𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B))) ⟶
      𝟙 R ⊗ₘ ((p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev)) :=
  (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ p.evInterchange.inv)

/-- Step 3 (b) for the cell of `sigmaCell`: `Σ_{E₁,e}⁻¹ ≈ (R ⊗ Σ_{e,e})⁻¹`, with `Σ_{e,e} = evInterchange`. -/
private theorem heq_theta : HEq (interchanger (𝟙 R ⊗ₘ p.ev) p.ev).inv (exTheta p) := by
  unfold exTheta
  rw [evInterchange_eq_interchanger]
  exact (heq_gm4_ii p).symm

end Assembly

/-- **The coherence cells of the Gray Swallowtail agree** (DAG node `lem_gray_swallowtail_coherence_cells`;
Pstrągowski lines 1112-1245): `K_L = K_R` as 2-cells `g ⊙ g ⇒ Z`, for `kL` of
`Gray.SwallowtailLeftSide` and `kR` of `Gray.SwallowtailRightSide`. Independent of `α`, `β` and of the
hom equivalences: only the Gray axioms (GM0)-(GM4) and the 2-category structure enter.

**Proof** (the node's steps 1-7).
1. `Σ_{g,e}⁻¹` (the cell `(interchanger (triangleOneCell c e) e).inv` of `kL`): write `g = S' ⊙ E'` with
   `S' = l•_R ⊙ (c ⊗ R) ⊙ a` and `E' = (R ⊗ e) ⊙ r_R` (`Category.assoc` in the 2-category `B`) and apply
   (GM2) (i) `interchanger_comp_left` (`lem_gray_interchanger_comp`), then again along the cast factors
   `l•_R`, `a`, `r_R` of `S'` and `E'`, whose interchangers are casts (`interchanger_hom_eq` of
   `Cattrace.Bicategory.Monoidal.Gray.InterchangerHom`, `lem_gray_interchanger_hom_eqToHom`: every
   `Σ_{f,k}` is `χ⁻¹ ≫ ⊗.map₂ (eqToHom _) ≫ χ`, and the tensorators at a pair with an identity or cast
   component are casts, `tensor_mapComp_id_left/right`, `tensor_map_eqToHom`). Hence
   `Σ_{g,e}⁻¹ = cast ; (Σ_{S,e}⁻¹ ▷ E₁) ; cast ; ((S ⊗ LR) ◁ Σ_{E₁,e}⁻¹) ; cast` with
   `Σ_{S,e} = interchanger (c ⊗ₘ 𝟙 R) e` and `Σ_{E₁,e} = interchanger (𝟙 R ⊗ₘ e) e`.
2. `Σ_{c,g}⁻¹` (the cell `(sigmaCG p).inv = (interchanger c (triangleOneCell c e)).inv` of `kR`): likewise
   by (GM2) (ii) `interchanger_comp_right`, `Σ_{c,g}⁻¹ = cast ; (S ◁ Σ_{c,E₁}⁻¹) ; cast ;
   (Σ_{c,S}⁻¹ ▷ (RL ⊗ E₁)) ; cast` with `Σ_{c,S} = interchanger c (c ⊗ₘ 𝟙 R) = sigmaCS` (the cell of `kL`,
   Pstrągowski's `Σ_{c,c} ⊗ R`) and `Σ_{c,E₁} = interchanger c (𝟙 R ⊗ₘ e)`.
3. (GM4) `lem_gray_interchanger_tensor`: `Σ_{S,e} = Σ_{c⊗R,e} = Σ_{c,R⊗e} = Σ_{c,E₁}` up to casts
   (`interchanger_tensorHom_id_id_tensorHom_heq c R e`, read as an equation by `conj_eqToHom_iff_heq`);
   `Σ_{E₁,e} = Σ_{R⊗e,e} = R ⊗ Σ_{e,e}` up to casts (`id_tensorHom_interchanger_heq R e e`), where
   `R ⊗ Σ_{e,e} = (tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ (interchanger e e).hom)` is the cell of `sigmaCell` in `kR`
   by `evInterchange_eq_interchanger` (`GraySwallowtailForm`).
4. Substituting 1 and 3 into `kL` (`whiskerLeft_comp`, `comp_whiskerRight`, whiskerings of casts are casts,
   `eqToHom_trans`): `kL = cast ; [S ◁ (Σ_{c,E₁}⁻¹ ▷ E₁)] ; cast ; [S ◁ ((c ⊗ RLR) ◁ (R ⊗ Σ_{e,e})⁻¹)] ;
   cast ; [(Σ_{c,S}⁻¹ ▷ (R ⊗ e ⊗ LR)) ▷ E₁] ; cast`.
5. Substituting 2 into `kR`: `kR = cast ; [(S ◁ Σ_{c,E₁}⁻¹) ▷ E₁] ; cast ; [(Σ_{c,S}⁻¹ ▷ (RLR ⊗ e)) ▷ E₁] ;
   cast ; [S ◁ ((RL ⊗ c ⊗ R) ◁ (R ⊗ Σ_{e,e})⁻¹)] ; cast`; the associator `α_` of `kR` is a cast
   (`Bicategory.Strict.associator_eqToIso`).
6. The first cells agree: `S ◁ (Σ_{c,E₁}⁻¹ ▷ E₁)` and `(S ◁ Σ_{c,E₁}⁻¹) ▷ E₁` are `whisker_assoc` up to the
   associators, which are casts; two casts between the same 1-cells are equal.
7. The remaining two cells act on disjoint blocks of `S ⊙ (c ⊗ RLR) ⊙ (RLR ⊗ e) ⊙ E₁`: `Σ_{c,S}⁻¹` on the
   first two factors, `(R ⊗ Σ_{e,e})⁻¹` on the last two; `kL` applies the second then the first, `kR` the
   first then the second, and `whisker_exchange` (with the casts between the bracketings) makes the two
   orders equal. With 6, `kL = kR`. Pstrągowski's "inside regions" are this interchange square and the
   associators. ∎ -/
theorem kL_eq_kR : kL p = kR p := by
  apply eq_of_heq
  refine HEq.trans
    (heq_kL p (congrArg (fun w => lunitInv R ≫ (sWord p ≫ (assoc R L R ≫ (w ≫ runit R)))) (mid_sigmaGE_eq p))
      (by gray_cells))
    (HEq.trans ?_ (heq_kR p (congrArg (fun w => lunitInv R ≫ (w ≫ tailWord p)) (mid_sigmaCG_eq p))
      (by gray_cells)).symm)
  simp only [Category.assoc]
  -- the first blocks (`Σ_{S,e}⁻¹` resp. `Σ_{c,E₁}⁻¹`, step 6) and the rest
  refine heq_comp (by gray_cells) (by gray_cells) (phiOut_eq_zWord p) ?_ ?_
  · refine HEq.trans (heq_flat_mid₄ _ _ _ _ _ _ _) (HEq.trans ?_ (heq_flat_wr₄ _ _ _ _ _ _ _).symm)
    exact heq_block rfl (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _) rfl
      (heq_one_cell rfl (tensorObj_assoc _ _ _) (by gray_cells))
      (heq_one_cell (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _) (by gray_cells))
      (heq_one_cell (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _) (by gray_cells))
      (heq_gm4_iii p) (heq_one_cell (tensorObj_assoc _ _ _) rfl (by gray_cells))
  -- the interchange square (step 7)
  refine HEq.trans (heq_eqToHom_comp _ _) (HEq.trans ?_ (heq_eqToHom_comp _ _).symm)
  refine HEq.trans ?_ (HEq.trans
    (heq_of_eq (exchange_nested exU (sigmaCS p).inv exM (exTheta p) exV)) ?_)
  · -- `K_L`'s tail is `θ` then `η`
    refine heq_comp (by gray_cells) (by gray_cells) (by gray_cells) ?_
      (HEq.trans (heq_eqToHom_comp _ _) ?_)
    · refine HEq.trans (heq_flat_mid₆ _ _ _ _ _ _ _ _ _) (HEq.trans ?_ (heq_flat₃ _ _ _ _ _).symm)
      exact heq_block rfl (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _) rfl
        (heq_one_cell rfl (tensorObj_assoc _ _ _) (by gray_cells))
        (heq_one_cell (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _) (by gray_cells))
        (heq_one_cell (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _) (by gray_cells))
        (heq_theta p) (heq_one_cell (tensorObj_assoc _ _ _) rfl (by gray_cells))
    · unfold sigmaCellL
      refine HEq.trans (heq_flat₂ _ _ _ _) ?_
      exact heq_block rfl rfl rfl rfl HEq.rfl (heq_one_cell rfl rfl (by gray_cells))
        (heq_one_cell rfl rfl (by gray_cells)) HEq.rfl (heq_one_cell rfl rfl (by gray_cells))
  · -- `K_R`'s tail is `η` then `θ`
    refine heq_comp (by gray_cells) (by gray_cells) (by gray_cells) ?_
      (HEq.trans ?_ (heq_eqToHom_comp _ _).symm)
    · refine HEq.trans ?_ (heq_flat_wr₂ _ _ _ _ _).symm
      exact heq_block rfl rfl rfl rfl (heq_one_cell rfl rfl (by gray_cells))
        (heq_one_cell rfl rfl (by gray_cells)) (heq_one_cell rfl rfl (by gray_cells)) HEq.rfl
        (heq_one_cell rfl rfl (by gray_cells))
    · unfold sigmaCell
      refine HEq.trans (heq_flat₃ _ _ _ _ _) (HEq.trans ?_ (heq_flat₅ _ _ _ _ _ _ _).symm)
      exact heq_block rfl rfl rfl rfl (heq_one_cell rfl rfl (by gray_cells)) HEq.rfl HEq.rfl HEq.rfl HEq.rfl

end Cattrace.MonoidalBicategory.DualPair
