import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Syntax
import Cattrace.Bicategory.Monoidal.Quasistrict

/-!
# The canonical form of a coherence word's positioned braidings (P3 of `coord/changes/rebr_refounding.md`)

`Word.eval_eq_of_braids_eq`: in a quasistrict `B`, two coherence words with the same positioned braidings are the same 1-cell.
The strictness fields of `coord/changes/quasistrict.md` are used through `open scoped Cattrace.Quasistrict` (the scoped instances
`IsGrayMonoid B`, `Bicategory.Strict B` of the tool module) and Gray.lean's derived lemmas; nothing in this module is a simp lemma.

Design (PLAN_BOOKKEEPING_LEAF.md §2, P3): the canonical cell of a positioned-braiding list is `Option`-valued and computed on the
STRANDS of the source object, `canonicalAux l src t : Option (stackU src ⟶ t.eval)`, with the well-formedness of each step a
decidable `if` on lists; `canonicalOf l s t` prefixes the cast `s.eval = stackU s.strands`. The theorem
`Word.eval_canonicalOf : canonicalOf w.braids s t = some w.eval` is an induction on `w`, with the whiskering cases through the
braids-shift lemma and `some`-conditional lemmas. No `HEq`: every intermediate object is `stackU` of a list, and every equation is
between terms of the same type.
-/

set_option linter.unusedSectionVars false

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod Cattrace.Quasistrict

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

section Stack

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryStruct B]

/-- The right-nested stacking of a list of strands, with the unit at the end: `x₁ ⊗ (x₂ ⊗ (… ⊗ I))`. -/
def stackU : List B → B
  | [] => unitObj B
  | x :: xs => x ⊗ stackU xs

/-- A list of strands nested under an object: `x₁ ⊗ (x₂ ⊗ (… ⊗ X))`. -/
def nestL : List B → B → B
  | [], X => X
  | x :: xs, X => x ⊗ nestL xs X

/-- A 1-cell nested under a list of strands: `𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (… ⊗ₘ f))`. -/
def nestLHom : (pre : List B) → {X Y : B} → (X ⟶ Y) → (nestL pre X ⟶ nestL pre Y)
  | [], _, _, f => f
  | x :: xs, _, _, f => 𝟙 x ⊗ₘ nestLHom xs f

@[simp] theorem stackU_nil : stackU ([] : List B) = unitObj B := rfl
@[simp] theorem stackU_cons (x : B) (xs : List B) : stackU (x :: xs) = x ⊗ stackU xs := rfl
@[simp] theorem nestL_nil (X : B) : nestL [] X = X := rfl
@[simp] theorem nestL_cons (x : B) (xs : List B) (X : B) : nestL (x :: xs) X = x ⊗ nestL xs X := rfl
@[simp] theorem nestLHom_nil {X Y : B} (f : X ⟶ Y) : nestLHom [] f = f := rfl
@[simp] theorem nestLHom_cons (x : B) (xs : List B) {X Y : B} (f : X ⟶ Y) :
    nestLHom (x :: xs) f = 𝟙 x ⊗ₘ nestLHom xs f := rfl

/-- `stackU (pre ++ l) = nestL pre (stackU l)` (definitional step by step; propositional for a variable `pre`). -/
theorem stackU_append_eq_nestL (pre l : List B) : stackU (pre ++ l) = nestL pre (stackU l) := by
  induction pre with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem nestL_append (p q : List B) (X : B) : nestL (p ++ q) X = nestL p (nestL q X) := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp [ih]

end Stack

section Quasistrict

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B]

/-- `stackU (l₁ ++ l₂) = stackU l₁ ⊗ stackU l₂` (quasistrict: `unit_tensorObj`, `tensorObj_assoc`). -/
theorem stackU_append (l₁ l₂ : List B) : stackU (l₁ ++ l₂) = stackU l₁ ⊗ stackU l₂ := by
  induction l₁ with
  | nil => simp [unit_tensorObj]
  | cons x xs ih => simp [ih, tensorObj_assoc]

/-- The 0-cell of a tensor word is the stacking of its strands (quasistrict). -/
theorem Obj.eval_eq_stackU : ∀ s : Obj B, s.eval = stackU s.strands
  | .atom X => by simp [Obj.eval, Obj.strands, tensorObj_unit]
  | .tensor s t => by
      show s.eval ⊗ t.eval = stackU (s.strands ++ t.strands)
      rw [stackU_append, Obj.eval_eq_stackU s, Obj.eval_eq_stackU t]

/-- Two tensor words with the same strands have the same 0-cell (quasistrict). -/
theorem Obj.eval_eq_of_strands {s t : Obj B} (h : s.strands = t.strands) : s.eval = t.eval := by
  rw [Obj.eval_eq_stackU s, Obj.eval_eq_stackU t, h]

theorem nestL_eq (pre : List B) (X : B) : nestL pre X = stackU pre ⊗ X := by
  induction pre with
  | nil => simp [unit_tensorObj]
  | cons x xs ih => simp [ih, tensorObj_assoc]

/-- The canonical braiding step: the block crossing of the bundles `Z`, `W` under the strands `pre`, with `rest` above. -/
def braidStep (pre Z W rest : List B) : stackU (pre ++ Z ++ W ++ rest) ⟶ stackU (pre ++ W ++ Z ++ rest) :=
  eqToHom (by rw [List.append_assoc, List.append_assoc, stackU_append_eq_nestL, stackU_append, stackU_append,
      ← tensorObj_assoc]) ≫
    nestLHom pre (braid (stackU Z) (stackU W) ⊗ₘ 𝟙 (stackU rest)) ≫
    eqToHom (by rw [List.append_assoc, List.append_assoc, stackU_append_eq_nestL, stackU_append, stackU_append,
      ← tensorObj_assoc])

open Classical in
/-- The canonical cell of a positioned-braiding list from the strands `src` to the tensor word `t`: `none` when a step is not
well formed on the current strands or the end does not reach `t` (classical `if`: `B` has no decidable equality). -/
noncomputable def canonicalAux : List (List B × List B × List B) → (src : List B) → (t : Obj B) → Option (stackU src ⟶ t.eval)
  | [], src, t =>
      if h : src = t.strands then some (eqToHom (by rw [h, Obj.eval_eq_stackU])) else none
  | (pre, Z, W) :: l, src, t =>
      if h : src = pre ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length) then
        (canonicalAux l (pre ++ W ++ Z ++ src.drop (pre.length + Z.length + W.length)) t).map fun c =>
          eqToHom (congrArg stackU h) ≫ braidStep pre Z W (src.drop (pre.length + Z.length + W.length)) ≫ c
      else none

/-- The canonical cell between two tensor words along a positioned-braiding list. -/
noncomputable def canonicalOf (l : List (List B × List B × List B)) (s t : Obj B) : Option (s.eval ⟶ t.eval) :=
  (canonicalAux l s.strands t).map fun c => eqToHom (Obj.eval_eq_stackU s) ≫ c

/-! ### The braids of a whiskered word: the strands below are prefixed -/

/-- Prefix `q` to the strands below of a positioned braiding. -/
def shiftPre (q : List B) (x : List B × List B × List B) : List B × List B × List B := (q ++ x.1, x.2.1, x.2.2)

theorem shiftPre_shiftPre (q q' : List B) (x : List B × List B × List B) :
    shiftPre q (shiftPre q' x) = shiftPre (q ++ q') x := by
  simp [shiftPre, List.append_assoc]

/-- `braidsAux pre w` is `braids w` with `pre` prefixed to every strands-below list. -/
theorem Word.braidsAux_eq_map : ∀ {s t : Obj B} (w : Word s t) (pre : List B),
    w.braidsAux pre = (w.braidsAux []).map (shiftPre pre)
  | _, _, .id _, _ => rfl
  | _, _, .assoc _ _ _, _ => rfl
  | _, _, .assocInv _ _ _, _ => rfl
  | _, _, .braid s t, pre => by simp [Word.braidsAux, shiftPre]
  | _, _, .comp f g, pre => by
      simp only [Word.braidsAux, List.map_append]
      rw [Word.braidsAux_eq_map f pre, Word.braidsAux_eq_map g pre]
  | _, _, .whiskerL p f, pre => by
      simp only [Word.braidsAux, List.nil_append]
      rw [Word.braidsAux_eq_map f (pre ++ p.strands), Word.braidsAux_eq_map f p.strands, List.map_map]
      congr 1
      funext x
      simp [shiftPre, List.append_assoc]
  | _, _, .whiskerR f _, pre => by
      simp only [Word.braidsAux]
      exact Word.braidsAux_eq_map f pre

theorem Word.braids_whiskerL (p : Obj B) {s t : Obj B} (f : Word s t) :
    (Word.whiskerL p f).braids = f.braids.map (shiftPre p.strands) := by
  show f.braidsAux ([] ++ p.strands) = _
  rw [List.nil_append, Word.braidsAux_eq_map f p.strands]

theorem Word.braids_whiskerR {s t : Obj B} (f : Word s t) (q : Obj B) : (Word.whiskerR f q).braids = f.braids := rfl

theorem Word.braids_comp {s t r : Obj B} (f : Word s t) (g : Word t r) : (f.comp g).braids = f.braids ++ g.braids := rfl

/-! ### HEq toolkit: congruences of 1-cells across equal 0-cells (the "generalize then subst" discipline) -/

theorem heq_comp' {X X' Y Y' Z Z' : B} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst hX; subst hY; subst hZ; cases hf; cases hg; rfl

theorem heq_tensorHom' {X X' Y Y' Z Z' W W' : B} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hW : W = W')
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Z ⟶ W} {g' : Z' ⟶ W'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  subst hX; subst hY; subst hZ; subst hW; cases hf; cases hg; rfl

theorem heq_eqToHom_eqToHom' {a a' b b' : B} (ha : a = a') (p : a = b) (q : a' = b') : HEq (eqToHom p) (eqToHom q) := by
  subst ha; subst p; subst q; rfl

theorem heq_braid' {X X' Y Y' : B} (hX : X = X') (hY : Y = Y') : HEq (braid X Y) (braid X' Y') := by
  subst hX; subst hY; rfl

theorem heq_tensorHom_assoc {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    HEq ((f ⊗ₘ g) ⊗ₘ h) (f ⊗ₘ (g ⊗ₘ h)) :=
  Pseudofunctor.map_congr_heq IsGrayMonoid.assocSource_eq (f ×ₘ (g ×ₘ h))

theorem heq_tensorHom_id_unit {X Y : B} (f : X ⟶ Y) : HEq (f ⊗ₘ 𝟙 (unitObj B)) f :=
  Pseudofunctor.map_congr_heq IsGrayMonoid.rightUnitSource_eq f

theorem heq_id_unit_tensorHom {X Y : B} (f : X ⟶ Y) : HEq (𝟙 (unitObj B) ⊗ₘ f) f :=
  Pseudofunctor.map_congr_heq IsGrayMonoid.leftUnitSource_eq f

/-- Two 1-cells out of the same object, each preceded by a cast, are equal iff they are HEq. -/
theorem eqToHom_comp_eq_eqToHom_comp_iff_heq {S X X' T : B} (p : S = X) (p' : S = X') (A : X ⟶ T) (A' : X' ⟶ T) :
    eqToHom p ≫ A = eqToHom p' ≫ A' ↔ HEq A A' := by
  subst p; subst p'; simp

/-! ### The structural HEq facts of nesting -/

theorem heq_nestLHom_append (p q : List B) {X Y : B} (x : X ⟶ Y) :
    HEq (nestLHom (p ++ q) x) (nestLHom p (nestLHom q x)) := by
  induction p with
  | nil => exact HEq.rfl
  | cons a p ih =>
      exact heq_tensorHom' rfl rfl (nestL_append p q X) (nestL_append p q Y) HEq.rfl ih

theorem heq_id_tensorHom_nestLHom : ∀ (q : Obj B) {X Y : B} (x : X ⟶ Y), HEq (𝟙 q.eval ⊗ₘ x) (nestLHom q.strands x)
  | .atom a, X, Y, x => HEq.rfl
  | .tensor p q, X, Y, x => by
      show HEq (𝟙 (p.eval ⊗ q.eval) ⊗ₘ x) (nestLHom (p.strands ++ q.strands) x)
      rw [← id_tensorHom_id]
      refine (heq_tensorHom_assoc _ _ _).trans ?_
      refine (heq_tensorHom' rfl rfl (by rw [Obj.eval_eq_stackU q, ← nestL_eq]) (by rw [Obj.eval_eq_stackU q, ← nestL_eq])
        HEq.rfl (heq_id_tensorHom_nestLHom q x)).trans ?_
      refine (heq_id_tensorHom_nestLHom p (nestLHom q.strands x)).trans ?_
      exact (heq_nestLHom_append p.strands q.strands x).symm

theorem heq_nestLHom_tensorHom_id (pre : List B) {X Y : B} (x : X ⟶ Y) (Q : B) :
    HEq (nestLHom pre x ⊗ₘ 𝟙 Q) (nestLHom pre (x ⊗ₘ 𝟙 Q)) := by
  induction pre with
  | nil => exact HEq.rfl
  | cons a pre ih =>
      refine (heq_tensorHom_assoc _ _ _).trans ?_
      exact heq_tensorHom' rfl rfl (by rw [nestL_eq, nestL_eq, tensorObj_assoc]) (by rw [nestL_eq, nestL_eq, tensorObj_assoc])
        HEq.rfl ih

theorem eqToHom_eq_eqToHom_comp_eqToHom {S X T : B} (r : S = T) (p : S = X) (q : X = T) :
    eqToHom r = eqToHom p ≫ eqToHom q := by
  subst p; subst q; simp

theorem heq_id' {a a' : B} (h : a = a') : HEq (𝟙 a) (𝟙 a') := by subst h; rfl

theorem canonicalAux_cons_of_ne {pre Z W : List B} {l : List (List B × List B × List B)} {src : List B} {t : Obj B}
    (h : ¬ src = pre ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length)) :
    canonicalAux ((pre, Z, W) :: l) src t = none := by
  simp only [canonicalAux]
  rw [dif_neg h]

/-- The canonical cell depends on the source strands only up to the cast. -/
theorem canonicalAux_congr_src (l : List (List B × List B × List B)) {src src' : List B} (h : src = src') (t : Obj B) :
    canonicalAux l src t = (canonicalAux l src' t).map fun c => eqToHom (congrArg stackU h) ≫ c := by
  subst h
  simp

/-! ### The base cases -/

theorem canonicalAux_nil_of_eq {src : List B} {t : Obj B} (h : src = t.strands) :
    canonicalAux [] src t = some (eqToHom (by rw [h, Obj.eval_eq_stackU])) := by
  simp only [canonicalAux]
  rw [dif_pos h]

theorem canonicalAux_nil_of_ne {src : List B} {t : Obj B} (h : src ≠ t.strands) : canonicalAux [] src t = none := by
  simp only [canonicalAux]
  rw [dif_neg h]

theorem canonicalAux_cons_of_eq {pre Z W : List B} {l : List (List B × List B × List B)} {src : List B} {t : Obj B}
    (h : src = pre ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length)) :
    canonicalAux ((pre, Z, W) :: l) src t =
      (canonicalAux l (pre ++ W ++ Z ++ src.drop (pre.length + Z.length + W.length)) t).map fun c =>
        eqToHom (congrArg stackU h) ≫ braidStep pre Z W (src.drop (pre.length + Z.length + W.length)) ≫ c := by
  simp only [canonicalAux]
  rw [dif_pos h]

/-! ### The three `some`-conditional lemmas and the theorem -/

/-- Appending braid lists composes the canonical cells (when the first reaches `m`). -/
theorem canonicalAux_append_of_some : ∀ {l₁ l₂ : List (List B × List B × List B)} {src : List B} {m : Obj B}
    {c₁ : stackU src ⟶ m.eval}, canonicalAux l₁ src m = some c₁ → ∀ (t : Obj B),
    canonicalAux (l₁ ++ l₂) src t =
      (canonicalAux l₂ m.strands t).map fun c => c₁ ≫ eqToHom (Obj.eval_eq_stackU m) ≫ c
  | [], l₂, src, m, c₁, h, t => by
      by_cases hs : src = m.strands
      · rw [canonicalAux_nil_of_eq hs] at h
        obtain rfl := Option.some.inj h
        rw [List.nil_append, canonicalAux_congr_src l₂ hs t]
        congr 1
        funext c
        rw [← Category.assoc, eqToHom_trans]
      · rw [canonicalAux_nil_of_ne hs] at h
        cases h
  | (pre, Z, W) :: l₁, l₂, src, m, c₁, h, t => by
      by_cases hw : src = pre ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length)
      · rw [canonicalAux_cons_of_eq hw] at h
        obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 h
        rw [List.cons_append, canonicalAux_cons_of_eq hw, canonicalAux_append_of_some hc' t, Option.map_map]
        congr 1
        funext c
        simp only [Function.comp, Category.assoc]
      · rw [canonicalAux_cons_of_ne hw] at h
        cases h

theorem heq_nestLHom' (pre : List B) {X X' Y Y' : B} (hX : X = X') (hY : Y = Y') {x : X ⟶ Y} {x' : X' ⟶ Y'}
    (h : HEq x x') : HEq (nestLHom pre x) (nestLHom pre x') := by
  subst hX; subst hY; cases h; rfl

/-- A braiding step under more strands is the step whiskered by their identity (HEq of 1-cells). -/
theorem heq_braidStep_shift (p : Obj B) (pre Z W rest : List B) :
    HEq (braidStep (p.strands ++ pre) Z W rest) (𝟙 p.eval ⊗ₘ braidStep pre Z W rest) := by
  unfold braidStep
  rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom, id_tensorHom_eqToHom]
  have hX : stackU (p.strands ++ pre ++ Z ++ W ++ rest) = p.eval ⊗ stackU (pre ++ Z ++ W ++ rest) := by
    simp only [List.append_assoc]; rw [stackU_append, ← Obj.eval_eq_stackU]
  have hZ : stackU (p.strands ++ pre ++ W ++ Z ++ rest) = p.eval ⊗ stackU (pre ++ W ++ Z ++ rest) := by
    simp only [List.append_assoc]; rw [stackU_append, ← Obj.eval_eq_stackU]
  have hY : nestL (p.strands ++ pre) ((stackU Z ⊗ stackU W) ⊗ stackU rest) =
      p.eval ⊗ nestL pre ((stackU Z ⊗ stackU W) ⊗ stackU rest) := by
    rw [nestL_append, nestL_eq p.strands, ← Obj.eval_eq_stackU]
  have hW : nestL (p.strands ++ pre) ((stackU W ⊗ stackU Z) ⊗ stackU rest) =
      p.eval ⊗ nestL pre ((stackU W ⊗ stackU Z) ⊗ stackU rest) := by
    rw [nestL_append, nestL_eq p.strands, ← Obj.eval_eq_stackU]
  exact heq_comp' hX hY hZ (heq_eqToHom_eqToHom' hX _ _)
    (heq_comp' hY hW hZ ((heq_nestLHom_append p.strands pre _).trans (heq_id_tensorHom_nestLHom p _).symm)
      (heq_eqToHom_eqToHom' hW _ _))

/-- A braiding step with more strands on top is the step whiskered on the right by their identity (HEq of 1-cells). -/
theorem heq_braidStep_whiskerR (pre Z W rest : List B) (q : Obj B) :
    HEq (braidStep pre Z W (rest ++ q.strands)) (braidStep pre Z W rest ⊗ₘ 𝟙 q.eval) := by
  unfold braidStep
  rw [comp_tensorHom_id, comp_tensorHom_id, eqToHom_tensorHom_id, eqToHom_tensorHom_id]
  have hR : stackU (rest ++ q.strands) = stackU rest ⊗ q.eval := by rw [stackU_append, ← Obj.eval_eq_stackU]
  have hX : stackU (pre ++ Z ++ W ++ (rest ++ q.strands)) = stackU (pre ++ Z ++ W ++ rest) ⊗ q.eval := by
    rw [← List.append_assoc, stackU_append, ← Obj.eval_eq_stackU]
  have hZ : stackU (pre ++ W ++ Z ++ (rest ++ q.strands)) = stackU (pre ++ W ++ Z ++ rest) ⊗ q.eval := by
    rw [← List.append_assoc, stackU_append, ← Obj.eval_eq_stackU]
  have hY : nestL pre ((stackU Z ⊗ stackU W) ⊗ stackU (rest ++ q.strands)) =
      nestL pre ((stackU Z ⊗ stackU W) ⊗ stackU rest) ⊗ q.eval := by
    rw [hR]; simp only [nestL_eq, tensorObj_assoc]
  have hW : nestL pre ((stackU W ⊗ stackU Z) ⊗ stackU (rest ++ q.strands)) =
      nestL pre ((stackU W ⊗ stackU Z) ⊗ stackU rest) ⊗ q.eval := by
    rw [hR]; simp only [nestL_eq, tensorObj_assoc]
  have hcore : HEq (nestLHom pre (BraidedMonoidalBicategory.braid (stackU Z) (stackU W) ⊗ₘ 𝟙 (stackU (rest ++ q.strands))))
      (nestLHom pre (BraidedMonoidalBicategory.braid (stackU Z) (stackU W) ⊗ₘ 𝟙 (stackU rest)) ⊗ₘ 𝟙 q.eval) := by
    refine HEq.trans ?_ (heq_nestLHom_tensorHom_id pre _ q.eval).symm
    refine heq_nestLHom' pre (by rw [hR]; simp only [tensorObj_assoc]) (by rw [hR]; simp only [tensorObj_assoc]) ?_
    refine HEq.trans ?_ (heq_tensorHom_assoc _ _ _).symm
    refine heq_tensorHom' rfl rfl hR hR HEq.rfl ?_
    rw [id_tensorHom_id]
    exact heq_id' hR
  exact heq_comp' hX hY hZ (heq_eqToHom_eqToHom' hX _ _) (heq_comp' hY hW hZ hcore (heq_eqToHom_eqToHom' hW _ _))

theorem drop_shift (ps src pre Z W : List B) :
    (ps ++ src).drop ((ps ++ pre).length + Z.length + W.length) = src.drop (pre.length + Z.length + W.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
  congr 1
  simp
  omega

/-- Prefixing strands to every step is whiskering by the identity of the prefix (when the list reaches `t`). -/
theorem canonicalAux_shift_of_some (p : Obj B) : ∀ {l : List (List B × List B × List B)} {src : List B} {t : Obj B}
    {c : stackU src ⟶ t.eval}, canonicalAux l src t = some c →
    canonicalAux (l.map (shiftPre p.strands)) (p.strands ++ src) (p.tensor t) =
      some ((eqToHom (by rw [stackU_append, ← Obj.eval_eq_stackU]) ≫ (𝟙 p.eval ⊗ₘ c) :
        stackU (p.strands ++ src) ⟶ (p.tensor t).eval))
  | [], src, t, c, h => by
      by_cases hs : src = t.strands
      · rw [canonicalAux_nil_of_eq hs] at h
        obtain rfl := Option.some.inj h
        rw [List.map_nil, canonicalAux_nil_of_eq (t := p.tensor t) (show p.strands ++ src = p.strands ++ t.strands by rw [hs])]
        congr 1
        rw [id_tensorHom_eqToHom]
        exact eqToHom_eq_eqToHom_comp_eqToHom _ _ _
      · rw [canonicalAux_nil_of_ne hs] at h
        cases h
  | (pre, Z, W) :: l, src, t, c, h => by
      by_cases hw : src = pre ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length)
      · rw [canonicalAux_cons_of_eq hw] at h
        obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 h
        have hd := drop_shift p.strands src pre Z W
        have hw' : p.strands ++ src =
            (p.strands ++ pre) ++ Z ++ W ++ (p.strands ++ src).drop ((p.strands ++ pre).length + Z.length + W.length) := by
          rw [hd]
          conv_lhs => rw [hw]
          simp only [List.append_assoc]
        rw [List.map_cons, show shiftPre p.strands (pre, Z, W) = (p.strands ++ pre, Z, W) from rfl,
          canonicalAux_cons_of_eq hw',
          canonicalAux_congr_src _ (show (p.strands ++ pre) ++ W ++ Z ++
              (p.strands ++ src).drop ((p.strands ++ pre).length + Z.length + W.length) =
              p.strands ++ (pre ++ W ++ Z ++ src.drop (pre.length + Z.length + W.length)) by
            rw [hd]; simp only [List.append_assoc]),
          canonicalAux_shift_of_some p hc']
        simp only [Option.map_some]
        congr 1
        rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom]
        refine (eqToHom_comp_eq_eqToHom_comp_iff_heq _ _ _ _).2 ?_
        refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
        refine heq_comp' ?_ ?_ rfl ?_ ((eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _))
        · rw [hd]; simp only [List.append_assoc]; rw [stackU_append, ← Obj.eval_eq_stackU]
        · rw [hd]; simp only [List.append_assoc]; rw [stackU_append, ← Obj.eval_eq_stackU]
        · rw [hd]
          exact heq_braidStep_shift p pre Z W _
      · rw [canonicalAux_cons_of_ne hw] at h
        cases h

/-- Appending strands on top is whiskering by their identity on the right (when the list reaches `t`). -/
theorem canonicalAux_whiskerR_of_some (q : Obj B) : ∀ {l : List (List B × List B × List B)} {src : List B} {t : Obj B}
    {c : stackU src ⟶ t.eval}, canonicalAux l src t = some c →
    canonicalAux l (src ++ q.strands) (t.tensor q) =
      some ((eqToHom (by rw [stackU_append, ← Obj.eval_eq_stackU]) ≫ (c ⊗ₘ 𝟙 q.eval) :
        stackU (src ++ q.strands) ⟶ (t.tensor q).eval))
  | [], src, t, c, h => by
      by_cases hs : src = t.strands
      · rw [canonicalAux_nil_of_eq hs] at h
        obtain rfl := Option.some.inj h
        rw [canonicalAux_nil_of_eq (t := t.tensor q) (show src ++ q.strands = t.strands ++ q.strands by rw [hs])]
        congr 1
        rw [eqToHom_tensorHom_id]
        exact eqToHom_eq_eqToHom_comp_eqToHom _ _ _
      · rw [canonicalAux_nil_of_ne hs] at h
        cases h
  | (pre, Z, W) :: l, src, t, c, h => by
      by_cases hw : src = pre ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length)
      · rw [canonicalAux_cons_of_eq hw] at h
        obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 h
        have hd : (src ++ q.strands).drop (pre.length + Z.length + W.length) =
            src.drop (pre.length + Z.length + W.length) ++ q.strands := by
          apply List.drop_append_of_le_length
          rw [hw]; simp; omega
        have hw' : src ++ q.strands = pre ++ Z ++ W ++ (src ++ q.strands).drop (pre.length + Z.length + W.length) := by
          rw [hd]
          conv_lhs => rw [hw]
          simp only [List.append_assoc]
        rw [canonicalAux_cons_of_eq hw',
          canonicalAux_congr_src _ (show pre ++ W ++ Z ++ (src ++ q.strands).drop (pre.length + Z.length + W.length) =
              (pre ++ W ++ Z ++ src.drop (pre.length + Z.length + W.length)) ++ q.strands by
            rw [hd]; simp only [List.append_assoc]),
          canonicalAux_whiskerR_of_some q hc']
        simp only [Option.map_some]
        congr 1
        rw [comp_tensorHom_id, comp_tensorHom_id, eqToHom_tensorHom_id]
        refine (eqToHom_comp_eq_eqToHom_comp_iff_heq _ _ _ _).2 ?_
        refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
        refine heq_comp' ?_ ?_ rfl ?_ ((eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _))
        · rw [hd, ← List.append_assoc, stackU_append, ← Obj.eval_eq_stackU]
        · rw [hd, ← List.append_assoc, stackU_append, ← Obj.eval_eq_stackU]
        · rw [hd]
          exact heq_braidStep_whiskerR pre Z W _ q
      · rw [canonicalAux_cons_of_ne hw] at h
        cases h

/-- The canonical cell of a word's positioned braidings is the word's 1-cell (up to the source cast). -/
theorem Word.canonicalAux_braids : ∀ {s t : Obj B} (w : Word s t),
    canonicalAux w.braids s.strands t = some (eqToHom (Obj.eval_eq_stackU s).symm ≫ w.eval)
  | _, _, .id s => by
      rw [show (Word.id s).braids = [] from rfl, canonicalAux_nil_of_eq rfl]
      simp [Word.eval]
  | _, _, .assoc s t r => by
      rw [show (Word.assoc s t r).braids = [] from rfl,
        canonicalAux_nil_of_eq (show ((s.tensor t).tensor r).strands = (s.tensor (t.tensor r)).strands by
          simp [Obj.strands, List.append_assoc])]
      simp only [Word.eval, assoc_eqToHom]
      congr 1
      exact eqToHom_eq_eqToHom_comp_eqToHom _ _ _
  | _, _, .assocInv s t r => by
      rw [show (Word.assocInv s t r).braids = [] from rfl,
        canonicalAux_nil_of_eq (show (s.tensor (t.tensor r)).strands = ((s.tensor t).tensor r).strands by
          simp [Obj.strands, List.append_assoc])]
      simp only [Word.eval, assocInv_eqToHom]
      congr 1
      exact eqToHom_eq_eqToHom_comp_eqToHom _ _ _
  | _, _, .braid s t => by
      have hrest : (s.strands ++ t.strands).drop (([] : List B).length + s.strands.length + t.strands.length) = [] := by
        apply List.drop_eq_nil_of_le; simp
      show canonicalAux [([], s.strands, t.strands)] (s.strands ++ t.strands) (t.tensor s) =
        some (eqToHom (Obj.eval_eq_stackU (s.tensor t)).symm ≫ BraidedMonoidalBicategory.braid s.eval t.eval)
      rw [canonicalAux_cons_of_eq (by rw [hrest]; simp),
        canonicalAux_nil_of_eq (t := t.tensor s) (show [] ++ t.strands ++ s.strands ++ (s.strands ++ t.strands).drop _ = t.strands ++ s.strands by
          rw [hrest]; simp),
        Option.map_some]
      congr 1
      refine (eqToHom_comp_eq_eqToHom_comp_iff_heq _ _ _ _).2 ?_
      unfold braidStep
      refine (comp_eqToHom_heq _ _).trans ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_))
      show HEq (BraidedMonoidalBicategory.braid (stackU s.strands) (stackU t.strands) ⊗ₘ 𝟙 (stackU _))
        (BraidedMonoidalBicategory.braid s.eval t.eval)
      refine (heq_tensorHom' rfl rfl (congrArg stackU hrest) (congrArg stackU hrest) HEq.rfl (heq_id' (congrArg stackU hrest))).trans ?_
      exact (heq_tensorHom_id_unit _).trans (heq_braid' (Obj.eval_eq_stackU s).symm (Obj.eval_eq_stackU t).symm)
  | _, _, .comp f g => by
      rw [Word.braids_comp, canonicalAux_append_of_some (Word.canonicalAux_braids f), Word.canonicalAux_braids g]
      simp only [Option.map_some, Word.eval, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  | _, _, .whiskerL p f => by
      show canonicalAux (Word.whiskerL p f).braids (p.strands ++ _) (p.tensor _) = some (eqToHom _ ≫ (𝟙 p.eval ⊗ₘ f.eval))
      rw [Word.braids_whiskerL, canonicalAux_shift_of_some p (Word.canonicalAux_braids f)]
      congr 1
      rw [id_tensorHom_comp, id_tensorHom_eqToHom]
      exact (eqToHom_comp_eq_eqToHom_comp_iff_heq _ _ _ _).2 (eqToHom_comp_heq _ _)
  | _, _, .whiskerR f q => by
      show canonicalAux (Word.whiskerR f q).braids (_ ++ q.strands) (Obj.tensor _ q) = some (eqToHom _ ≫ (f.eval ⊗ₘ 𝟙 q.eval))
      rw [Word.braids_whiskerR, canonicalAux_whiskerR_of_some q (Word.canonicalAux_braids f)]
      congr 1
      rw [comp_tensorHom_id, eqToHom_tensorHom_id]
      exact (eqToHom_comp_eq_eqToHom_comp_iff_heq _ _ _ _).2 (eqToHom_comp_heq _ _)

/-- **Two coherence words with the same positioned braidings are the same 1-cell** (quasistrict `B`). -/
theorem Word.eval_eq_of_braids_eq {s t : Obj B} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) : w₁.eval = w₂.eval := by
  have h₁ := Word.canonicalAux_braids w₁
  have h₂ := Word.canonicalAux_braids w₂
  rw [h] at h₁
  rw [h₁] at h₂
  have := Option.some.inj h₂
  rw [eqToHom_comp_eq_eqToHom_comp_iff_heq] at this
  exact eq_of_heq this

/-- A braiding-free word is a cast. -/
theorem Word.eval_isCast_of_braids_nil {s t : Obj B} (w : Word s t) (h : w.braids = []) :
    ∃ p : s.eval = t.eval, w.eval = eqToHom p := by
  have h₁ := Word.canonicalAux_braids w
  rw [h] at h₁
  by_cases hs : s.strands = t.strands
  · rw [canonicalAux_nil_of_eq hs] at h₁
    exact ⟨_, ((eqToHom_comp_iff _ _ _).1 (Option.some.inj h₁).symm).trans (eqToHom_trans _ _)⟩
  · rw [canonicalAux_nil_of_ne hs] at h₁
    exact absurd h₁ (by simp)

end Quasistrict

end Cattrace.BraidedMonoidalBicategory
