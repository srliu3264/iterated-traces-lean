import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportSquares
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.BraidsShape

/-! # `ThreeFoldBraidCompat.TransportCanonical`: the canonical transport along a positioned-braiding list

G2 (p45 hand), 2026-10-30. Internal to P5 (imported by `ThreeFoldBraidCompat.TransportCast`; names not frozen). The 2-cell analogue
of G4's `canonicalAux` (`Canonical.lean`): for a template `w : Word s t` over `Obj (Option B)` and `f : X ⟶ X'` on the holes,
`Word.transport f w` is, up to casts, determined by `w.braids`, the source strands and `f` — it is the pasting, letter by letter, of the
pseudonaturality squares of the braiding steps in the 1-cells `homL f` carried by the strands (`f` on the holes, identities elsewhere).

- `homL f src`: the 1-cell carried by the strands `src : List (Option B)`, `stackU`-nested; `Obj.hom_heq_homL` compares it with `s.hom f`.
- `castSq`: the square between two casts over heterogeneously equal verticals (a cast); `pasteSq` with it is the identity up to HEq.
- `letterHom X pre Z W rest`, `letterSq f pre Z W rest`: the braiding step of one letter (G4's `braidStep` with the strands over
  `Option B` filled by `X`) and its pseudonaturality square `nestSqL pre (tensorSqR (braidNat (homL f Z) (homL f W)) (homL f rest))`,
  between cast squares.
- `transportAux f l src t`: the canonical transport along `l` from the strands `src` to the tensor word `t`, `none` when a step is not
  well formed (G4's `canonicalAux`, with its own 1-cell components `c`, `c'` and the square `θ : homL f src ≫ c' ⟶ c ≫ t.hom f`). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans Cattrace.Quasistrict

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The 1-cell carried by the strands -/

section HomL

/-- The strands over `Option B` filled by `X`. -/
abbrev fillL (X : B) (l : List (Option B)) : List B := l.map (·.getD X)

variable {X X' : B} (f : X ⟶ X')

/-- The 1-cell carried by one strand: `f` on the hole, the identity on a strand. -/
def atomHom : (x : Option B) → (x.getD X ⟶ x.getD X')
  | none => f
  | some Y => 𝟙 Y

/-- The 1-cell carried by a list of strands, `stackU`-nested. -/
def homL : (src : List (Option B)) → (stackU (fillL X src) ⟶ stackU (fillL X' src))
  | [] => 𝟙 (unitObj B)
  | x :: l => atomHom f x ⊗ₘ homL l

@[simp] theorem homL_nil : homL f ([] : List (Option B)) = 𝟙 (unitObj B) := rfl
@[simp] theorem homL_cons (x : Option B) (l : List (Option B)) : homL f (x :: l) = atomHom f x ⊗ₘ homL f l := rfl

theorem stackU_fillL_append (X : B) (l₁ l₂ : List (Option B)) :
    stackU (fillL X (l₁ ++ l₂)) = stackU (fillL X l₁) ⊗ stackU (fillL X l₂) := by
  rw [fillL, List.map_append, stackU_append]

/-- The 1-cell carried by concatenated strands is the tensor of the two (HEq: the objects reassociate). -/
theorem homL_append_heq : ∀ (l₁ l₂ : List (Option B)), HEq (homL f (l₁ ++ l₂)) (homL f l₁ ⊗ₘ homL f l₂)
  | [], l₂ => (heq_id_unit_tensorHom (homL f l₂)).symm
  | x :: l₁, l₂ => by
      rw [List.cons_append, homL_cons, homL_cons]
      refine HEq.trans (heq_tensorHom' rfl rfl (stackU_fillL_append X l₁ l₂) (stackU_fillL_append X' l₁ l₂) HEq.rfl
        (homL_append_heq l₁ l₂)) ?_
      exact (heq_tensorHom_assoc (atomHom f x) (homL f l₁) (homL f l₂)).symm

theorem Obj.eval_fill_eq_stackU (X : B) (s : Obj (Option B)) : (s.fill X).eval = stackU (fillL X s.strands) := by
  rw [Obj.eval_eq_stackU, Obj.strands_fill]

/-- The 1-cell on the hole of a tensor word is the 1-cell carried by its strands (HEq). -/
theorem Obj.hom_heq_homL : ∀ (s : Obj (Option B)), HEq (s.hom f) (homL f s.strands)
  | .atom none => (heq_tensorHom_id_unit f).symm
  | .atom (some Y) => (heq_tensorHom_id_unit (𝟙 Y)).symm
  | .tensor s t => by
      show HEq (s.hom f ⊗ₘ t.hom f) (homL f (s.strands ++ t.strands))
      refine HEq.trans ?_ (homL_append_heq f s.strands t.strands).symm
      exact heq_tensorHom' (Obj.eval_fill_eq_stackU X s) (Obj.eval_fill_eq_stackU X' s) (Obj.eval_fill_eq_stackU X t)
        (Obj.eval_fill_eq_stackU X' t) (Obj.hom_heq_homL s) (Obj.hom_heq_homL t)

end HomL

/-! ### Cast squares -/

section CastSq

/-- The square between two casts over heterogeneously equal verticals: a cast. -/
def castSq {A A' C C' : B} (p : A = A') (q : C = C') {v : A ⟶ C} {v' : A' ⟶ C'} (h : HEq v v') :
    v ≫ eqToHom q ⟶ eqToHom p ≫ v' :=
  eqToHom (by subst p q; cases h; simp)

omit [BraidedMonoidalBicategory B] in
/-- Two casts over equal upper 1-cells are heterogeneously equal. -/
theorem isCast_heq {X Y : B} {f g f' g' : X ⟶ Y} {θ : f ⟶ g} {θ' : f' ⟶ g'} (h : IsCast θ) (h' : IsCast θ') (hf : f = f') :
    HEq θ θ' := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := h'
  exact heq_eqToHom_eqToHom hf p q

theorem castSq_isCast {A A' C C' : B} (p : A = A') (q : C = C') {v : A ⟶ C} {v' : A' ⟶ C'} (h : HEq v v') :
    IsCast (castSq p q h) := IsCast.eqToHom _

omit [BraidedMonoidalBicategory B] in
/-- `pasteSq` respects heterogeneous equality of the squares over equal 1-cells. -/
theorem pasteSq_heq {V V₁ V₂ Y Y₁ Y₂ : B} {v : V ⟶ Y} {c₁ d₁ : V ⟶ V₁} {c₁' d₁' : Y ⟶ Y₁} {v₁ w₁ : V₁ ⟶ Y₁} {c₂ d₂ : V₁ ⟶ V₂}
    {c₂' d₂' : Y₁ ⟶ Y₂} {v₂ : V₂ ⟶ Y₂} (hc₁ : c₁ = d₁) (hc₁' : c₁' = d₁') (hv₁ : v₁ = w₁) (hc₂ : c₂ = d₂) (hc₂' : c₂' = d₂')
    {θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁} {θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂} {η₁ : v ≫ d₁' ⟶ d₁ ≫ w₁} {η₂ : w₁ ≫ d₂' ⟶ d₂ ≫ v₂}
    (h₁ : HEq θ₁ η₁) (h₂ : HEq θ₂ η₂) : HEq (pasteSq θ₁ θ₂) (pasteSq η₁ η₂) := by
  subst hc₁ hc₁' hv₁ hc₂ hc₂'; cases h₁; cases h₂; rfl

/-- Pasting a cast square on the left is the identity up to HEq. -/
theorem pasteSq_castSq_left_heq {A A' C C' : B} (p : A = A') (q : C = C') {v : A ⟶ C} {v' : A' ⟶ C'} (h : HEq v v')
    {V₂ Y₂ : B} {c : A' ⟶ V₂} {c' : C' ⟶ Y₂} {v₂ : V₂ ⟶ Y₂} (θ : v' ≫ c' ⟶ c ≫ v₂) :
    HEq (pasteSq (castSq p q h) θ) θ := by
  subst p q; cases h
  simp only [pasteSq, castSq, eqToHom_refl, Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, Bicategory.id_whiskerLeft, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  erw [Bicategory.eqToHom_whiskerRight]
  simp only [eqToHom_trans_assoc]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

/-- Pasting a cast square on the right is the identity up to HEq. -/
theorem pasteSq_castSq_right_heq {V Y V₁ Y₁ : B} {v : V ⟶ Y} {c : V ⟶ V₁} {c' : Y ⟶ Y₁} {v₁ : V₁ ⟶ Y₁} (θ : v ≫ c' ⟶ c ≫ v₁)
    {A' C' : B} (p : V₁ = A') (q : Y₁ = C') {v' : A' ⟶ C'} (h : HEq v₁ v') :
    HEq (pasteSq θ (castSq p q h)) θ := by
  subst p q; cases h
  simp only [pasteSq, castSq, eqToHom_refl, Bicategory.Strict.associator_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, Bicategory.whiskerRight_id, Category.assoc, eqToHom_trans_assoc]
  erw [Bicategory.whiskerLeft_eqToHom]
  simp only [eqToHom_trans]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

end CastSq

section HEqChains

universe u₁ v₁

variable {C : Type u₁} [Category.{v₁} C]

theorem heq_comp_right {a b c c' : C} {f : a ⟶ b} {g : b ⟶ c} {g' : b ⟶ c'} (hc : c = c') (h : HEq g g') :
    HEq (f ≫ g) (f ≫ g') := by
  subst hc; cases h; rfl

theorem heq_eqToHom_comp_left {a a' b c c' : C} (p : a = b) (p' : a' = b) {f : b ⟶ c} {f' : b ⟶ c'} (hc : c = c')
    (h : HEq f f') : HEq (eqToHom p ≫ f) (eqToHom p' ≫ f') := by
  subst p p' hc; cases h; rfl


/-- Heterogeneously equal morphisms are conjugate by the casts of their endpoints. -/
theorem eqToHom_comp_eq_comp_eqToHom_of_heq {W X Y Z : C} (p : W = Y) (q : X = Z) {f : W ⟶ X} {g : Y ⟶ Z} (h : HEq f g) :
    eqToHom p ≫ g = f ≫ eqToHom q := by
  subst p q; cases h; simp

end HEqChains

section CastSq

/-- **Pasting of squares is associative** up to HEq (the horizontals reassociate). -/
theorem pasteSq_assoc_heq {V V₁ V₂ V₃ Y Y₁ Y₂ Y₃ : B} {v : V ⟶ Y} {c₁ : V ⟶ V₁} {c₁' : Y ⟶ Y₁} {v₁ : V₁ ⟶ Y₁} {c₂ : V₁ ⟶ V₂}
    {c₂' : Y₁ ⟶ Y₂} {v₂ : V₂ ⟶ Y₂} {c₃ : V₂ ⟶ V₃} {c₃' : Y₂ ⟶ Y₃} {v₃ : V₃ ⟶ Y₃} (θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁)
    (θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂) (θ₃ : v₂ ≫ c₃' ⟶ c₃ ≫ v₃) :
    HEq (pasteSq (pasteSq θ₁ θ₂) θ₃) (pasteSq θ₁ (pasteSq θ₂ θ₃)) := by
  simp only [pasteSq, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Bicategory.whisker_assoc,
    Bicategory.comp_whiskerLeft, Bicategory.whiskerRight_comp, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc]
  repeat erw [Bicategory.eqToHom_whiskerRight]
  repeat erw [Bicategory.whiskerLeft_eqToHom]
  simp only [eqToHom_trans_assoc, eqToHom_trans]
  refine heq_eqToHom_comp_left _ _ (by simp only [Category.assoc]) ?_
  repeat' refine heq_comp_right (by simp only [Category.assoc]) ?_
  exact heq_eqToHom_eqToHom rfl _ _

end CastSq


/-! ### The braiding letter and its square -/

section Letter

variable {X X' : B} (f : X ⟶ X')

/-- The 1-cell carried by the strands `pre` nested over a 1-cell `v` (`f` on the holes, identities elsewhere). -/
def nestHomL : (pre : List (Option B)) → {V V' : B} → (V ⟶ V') → (nestL (fillL X pre) V ⟶ nestL (fillL X' pre) V')
  | [], _, _, v => v
  | x :: pre, _, _, v => atomHom f x ⊗ₘ nestHomL pre v

@[simp] theorem nestHomL_nil {V V' : B} (v : V ⟶ V') : nestHomL f [] v = v := rfl
@[simp] theorem nestHomL_cons (x : Option B) (pre : List (Option B)) {V V' : B} (v : V ⟶ V') :
    nestHomL f (x :: pre) v = atomHom f x ⊗ₘ nestHomL f pre v := rfl

/-- `homL f pre ⊗ₘ v` is the nested 1-cell (HEq: `nestL_eq`). -/
theorem homL_tensorHom_heq_nestHomL : ∀ (pre : List (Option B)) {V V' : B} (v : V ⟶ V'),
    HEq (homL f pre ⊗ₘ v) (nestHomL f pre v)
  | [], _, _, v => heq_id_unit_tensorHom v
  | x :: pre, _, _, v => by
      rw [homL_cons, nestHomL_cons]
      refine HEq.trans (heq_tensorHom_assoc (atomHom f x) (homL f pre) v) ?_
      exact heq_tensorHom' rfl rfl (nestL_eq _ _).symm (nestL_eq _ _).symm HEq.rfl (homL_tensorHom_heq_nestHomL pre v)

/-- A square nested under the strands `pre` (iterated `tensorSqL` by the 1-cells of the strands). -/
def nestSqL : (pre : List (Option B)) → {V Y V' Y' : B} → {v : V ⟶ V'} → {c : V ⟶ Y} → {c' : V' ⟶ Y'} → {v' : Y ⟶ Y'} →
    (v ≫ c' ⟶ c ≫ v') →
    (nestHomL f pre v ≫ nestLHom (fillL X' pre) c' ⟶ nestLHom (fillL X pre) c ≫ nestHomL f pre v')
  | [], _, _, _, _, _, _, _, _, θ => θ
  | x :: pre, _, _, _, _, _, _, _, _, θ => tensorSqL (atomHom f x) (nestSqL pre θ)

/-- The pseudonaturality square of the braiding in the 1-cells carried by two bundles. -/
abbrev braidSq (Z W : List (Option B)) :
    (homL f Z ⊗ₘ homL f W) ≫ BraidedMonoidalBicategory.braid (stackU (fillL X' Z)) (stackU (fillL X' W)) ⟶
      BraidedMonoidalBicategory.braid (stackU (fillL X Z)) (stackU (fillL X W)) ≫ (homL f W ⊗ₘ homL f Z) :=
  (braidNat (homL f Z) (homL f W)).hom

theorem letterHom_src_eq (X : B) (pre Z W rest : List (Option B)) :
    stackU (fillL X (pre ++ Z ++ W ++ rest)) = nestL (fillL X pre) ((stackU (fillL X Z) ⊗ stackU (fillL X W)) ⊗ stackU (fillL X rest)) := by
  simp only [fillL, List.map_append, List.append_assoc]
  rw [stackU_append_eq_nestL, stackU_append, stackU_append, ← tensorObj_assoc]

/-- The 1-cell of one braiding letter on the strands filled by `X` (G4's `braidStep` on the filled lists, with the cast of the
concatenation). -/
def letterHom (X : B) (pre Z W rest : List (Option B)) :
    stackU (fillL X (pre ++ Z ++ W ++ rest)) ⟶ stackU (fillL X (pre ++ W ++ Z ++ rest)) :=
  eqToHom (letterHom_src_eq X pre Z W rest) ≫
    nestLHom (fillL X pre)
      (BraidedMonoidalBicategory.braid (stackU (fillL X Z)) (stackU (fillL X W)) ⊗ₘ 𝟙 (stackU (fillL X rest))) ≫
    eqToHom (letterHom_src_eq X pre W Z rest).symm

/-- The 1-cell carried by `pre ++ Z ++ W ++ rest` is the nesting of the tensor of the bundles' 1-cells (HEq). -/
theorem homL_letter_heq (pre Z W rest : List (Option B)) :
    HEq (homL f (pre ++ Z ++ W ++ rest)) (nestHomL f pre ((homL f Z ⊗ₘ homL f W) ⊗ₘ homL f rest)) := by
  refine HEq.trans (homL_append_heq f (pre ++ Z ++ W) rest) ?_
  refine HEq.trans ?_ (homL_tensorHom_heq_nestHomL f pre _)
  refine HEq.trans (heq_tensorHom' (stackU_fillL_append X _ _) (stackU_fillL_append X' _ _) rfl rfl
    (homL_append_heq f (pre ++ Z) W) HEq.rfl) ?_
  refine HEq.trans (heq_tensorHom' (congrArg (· ⊗ _) (stackU_fillL_append X _ _)) (congrArg (· ⊗ _) (stackU_fillL_append X' _ _))
    rfl rfl (heq_tensorHom' (stackU_fillL_append X _ _) (stackU_fillL_append X' _ _) rfl rfl (homL_append_heq f pre Z) HEq.rfl)
    HEq.rfl) ?_
  refine HEq.trans (heq_tensorHom' (tensorObj_assoc _ _ _) (tensorObj_assoc _ _ _) rfl rfl
    (heq_tensorHom_assoc (homL f pre) (homL f Z) (homL f W)) HEq.rfl) ?_
  exact heq_tensorHom_assoc (homL f pre) (homL f Z ⊗ₘ homL f W) (homL f rest)

/-- The pseudonaturality square of one braiding letter in the 1-cells carried by the strands. -/
def letterSq (pre Z W rest : List (Option B)) :
    homL f (pre ++ Z ++ W ++ rest) ≫ letterHom X' pre Z W rest ⟶ letterHom X pre Z W rest ≫ homL f (pre ++ W ++ Z ++ rest) :=
  pasteSq (castSq (letterHom_src_eq X pre Z W rest) (letterHom_src_eq X' pre Z W rest) (homL_letter_heq f pre Z W rest))
    (pasteSq (nestSqL f pre (tensorSqR (braidSq f Z W) (homL f rest)))
      (castSq (letterHom_src_eq X pre W Z rest).symm (letterHom_src_eq X' pre W Z rest).symm
        (homL_letter_heq f pre W Z rest).symm))

end Letter

/-! ### The canonical transport along a braiding list -/

section TransportAux

variable {X X' : B} (f : X ⟶ X')

theorem homL_congr_heq {l l' : List (Option B)} (h : l = l') : HEq (homL f l) (homL f l') := by subst h; rfl

theorem stackU_fillL_eq_eval {src : List (Option B)} {t : Obj (Option B)} (h : src = t.strands) (X : B) :
    stackU (fillL X src) = (t.fill X).eval := by
  rw [h, Obj.eval_fill_eq_stackU]

theorem homL_heq_hom {src : List (Option B)} {t : Obj (Option B)} (h : src = t.strands) : HEq (homL f src) (t.hom f) := by
  subst h; exact (Obj.hom_heq_homL f t).symm

open Classical in
/-- **The canonical transport** along a positioned-braiding list `l` from the strands `src` to the tensor word `t`: the canonical
1-cells `c`, `c'` (filled by `X`, `X'`) and the square `homL f src ≫ c' ⟶ c ≫ t.hom f`; `none` when a step is not well formed on the
current strands or the end does not reach `t` (G4's `canonicalAux`). -/
noncomputable def transportAux : List (List (Option B) × List (Option B) × List (Option B)) → (src : List (Option B)) →
    (t : Obj (Option B)) →
    Option (Σ' (c : stackU (fillL X src) ⟶ (t.fill X).eval) (c' : stackU (fillL X' src) ⟶ (t.fill X').eval),
      (homL f src ≫ c' ⟶ c ≫ t.hom f))
  | [], src, t =>
      if h : src = t.strands then
        some ⟨eqToHom (stackU_fillL_eq_eval h X), eqToHom (stackU_fillL_eq_eval h X'),
          castSq (stackU_fillL_eq_eval h X) (stackU_fillL_eq_eval h X') (homL_heq_hom f h)⟩
      else none
  | (pre, Z, W) :: l, src, t =>
      if h : src = pre ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length) then
        (transportAux l (pre ++ W ++ Z ++ src.drop (pre.length + Z.length + W.length)) t).map fun x =>
          ⟨eqToHom (congrArg (fun l => stackU (fillL X l)) h) ≫ letterHom X pre Z W _ ≫ x.1,
           eqToHom (congrArg (fun l => stackU (fillL X' l)) h) ≫ letterHom X' pre Z W _ ≫ x.2.1,
           pasteSq (castSq (congrArg (fun l => stackU (fillL X l)) h) (congrArg (fun l => stackU (fillL X' l)) h)
             (homL_congr_heq f h)) (pasteSq (letterSq f pre Z W _) x.2.2)⟩
      else none

theorem transportAux_nil_of_eq {src : List (Option B)} {t : Obj (Option B)} (h : src = t.strands) :
    transportAux f [] src t =
      some ⟨eqToHom (stackU_fillL_eq_eval h X), eqToHom (stackU_fillL_eq_eval h X'),
        castSq (stackU_fillL_eq_eval h X) (stackU_fillL_eq_eval h X') (homL_heq_hom f h)⟩ := by
  simp only [transportAux]
  rw [dite_eq_left h]

theorem transportAux_nil_of_ne {src : List (Option B)} {t : Obj (Option B)} (h : src ≠ t.strands) :
    transportAux f [] src t = none := by
  simp only [transportAux]
  rw [dite_eq_right h]

theorem transportAux_cons_of_eq {pre Z W : List (Option B)} {l : List (List (Option B) × List (Option B) × List (Option B))}
    {src : List (Option B)} {t : Obj (Option B)} (h : src = pre ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length)) :
    transportAux f ((pre, Z, W) :: l) src t =
      (transportAux f l (pre ++ W ++ Z ++ src.drop (pre.length + Z.length + W.length)) t).map fun x =>
        ⟨eqToHom (congrArg (fun l => stackU (fillL X l)) h) ≫ letterHom X pre Z W _ ≫ x.1,
         eqToHom (congrArg (fun l => stackU (fillL X' l)) h) ≫ letterHom X' pre Z W _ ≫ x.2.1,
         pasteSq (castSq (congrArg (fun l => stackU (fillL X l)) h) (congrArg (fun l => stackU (fillL X' l)) h)
           (homL_congr_heq f h)) (pasteSq (letterSq f pre Z W _) x.2.2)⟩ := by
  simp only [transportAux]
  rw [dite_eq_left h]

theorem transportAux_cons_of_ne {pre Z W : List (Option B)} {l : List (List (Option B) × List (Option B) × List (Option B))}
    {src : List (Option B)} {t : Obj (Option B)} (h : ¬ src = pre ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length)) :
    transportAux f ((pre, Z, W) :: l) src t = none := by
  simp only [transportAux]
  rw [dite_eq_right h]

end TransportAux


/-! ### The structural lemmas: appending, shifting and whiskering braiding lists -/

section Structural

variable {X X' : B} (f : X ⟶ X')

/-- Extensionality of the triples of `transportAux`: equal 1-cells and heterogeneously equal squares. -/
theorem transportTriple_ext {src : List (Option B)} {t : Obj (Option B)} {c₁ c₂ : stackU (fillL X src) ⟶ (t.fill X).eval}
    {c₁' c₂' : stackU (fillL X' src) ⟶ (t.fill X').eval} {θ₁ : homL f src ≫ c₁' ⟶ c₁ ≫ t.hom f}
    {θ₂ : homL f src ≫ c₂' ⟶ c₂ ≫ t.hom f} (h₁ : c₁ = c₂) (h₂ : c₁' = c₂') (h₃ : HEq θ₁ θ₂) :
    (⟨c₁, c₁', θ₁⟩ : Σ' (c : stackU (fillL X src) ⟶ (t.fill X).eval) (c' : stackU (fillL X' src) ⟶ (t.fill X').eval),
      (homL f src ≫ c' ⟶ c ≫ t.hom f)) = ⟨c₂, c₂', θ₂⟩ := by
  subst h₁ h₂; cases h₃; rfl

/-- **Appending braiding lists pastes the canonical transports** (when the first reaches `m`): the 1-cells compose through the cast
`(m.fill X).eval = stackU (fillL X m.strands)` and the squares paste through the corresponding cast square. -/
theorem transportAux_append_of_some : ∀ {l₁ l₂ : List (List (Option B) × List (Option B) × List (Option B))} {src : List (Option B)}
    {m : Obj (Option B)}
    {x : Σ' (c : stackU (fillL X src) ⟶ (m.fill X).eval) (c' : stackU (fillL X' src) ⟶ (m.fill X').eval), (homL f src ≫ c' ⟶ c ≫ m.hom f)},
    transportAux f l₁ src m = some x → ∀ (t : Obj (Option B)),
    transportAux f (l₁ ++ l₂) src t = (transportAux f l₂ m.strands t).map fun y =>
      ⟨x.1 ≫ eqToHom (Obj.eval_fill_eq_stackU X m) ≫ y.1, x.2.1 ≫ eqToHom (Obj.eval_fill_eq_stackU X' m) ≫ y.2.1,
       pasteSq x.2.2 (pasteSq (castSq (Obj.eval_fill_eq_stackU X m) (Obj.eval_fill_eq_stackU X' m) (Obj.hom_heq_homL f m)) y.2.2)⟩
  | [], l₂, src, m, x, h, t => by
      by_cases hs : src = m.strands
      · rw [transportAux_nil_of_eq f hs] at h
        obtain rfl := Option.some.inj h
        subst hs
        rw [List.nil_append]
        symm
        refine (Option.map_congr fun y _ => ?_).trans Option.map_id'
        obtain ⟨c, c', θ⟩ := y
        dsimp only
        refine transportTriple_ext f ?_ ?_ ?_
        · simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        · simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        · exact (pasteSq_castSq_left_heq _ _ _ _).trans (pasteSq_castSq_left_heq _ _ _ _)
      · rw [transportAux_nil_of_ne f hs] at h
        cases h
  | (pre, Z, W) :: l₁, l₂, src, m, x, h, t => by
      by_cases hw : src = pre ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length)
      · rw [transportAux_cons_of_eq f hw] at h
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
        rw [List.cons_append, transportAux_cons_of_eq f hw, transportAux_append_of_some hy t, Option.map_map]
        congr 1
        funext z
        dsimp only [Function.comp]
        refine transportTriple_ext f ?_ ?_ ?_
        · simp only [Category.assoc]
        · simp only [Category.assoc]
        · exact ((pasteSq_assoc_heq _ _ _).trans (pasteSq_heq rfl rfl rfl (by simp only [Category.assoc])
            (by simp only [Category.assoc]) HEq.rfl (pasteSq_assoc_heq _ _ _))).symm
      · rw [transportAux_cons_of_ne f hw] at h
        cases h


/-- `transportAux` depends on the source strands only up to the cast. -/
theorem transportAux_congr_src (l : List (List (Option B) × List (Option B) × List (Option B))) {src src' : List (Option B)}
    (h : src = src') (t : Obj (Option B)) :
    transportAux f l src t = (transportAux f l src' t).map fun y =>
      ⟨eqToHom (congrArg (fun l => stackU (fillL X l)) h) ≫ y.1, eqToHom (congrArg (fun l => stackU (fillL X' l)) h) ≫ y.2.1,
       pasteSq (castSq (congrArg (fun l => stackU (fillL X l)) h) (congrArg (fun l => stackU (fillL X' l)) h) (homL_congr_heq f h))
         y.2.2⟩ := by
  subst h
  symm
  refine (Option.map_congr fun y _ => ?_).trans Option.map_id'
  obtain ⟨c, c', θ⟩ := y
  dsimp only
  refine transportTriple_ext f ?_ ?_ ?_
  · simp only [eqToHom_refl, Category.id_comp]
  · simp only [eqToHom_refl, Category.id_comp]
  · exact pasteSq_castSq_left_heq _ _ _ _

/-! #### Casts through the whiskerings -/

/-- `u ⊗ θ` is a cast when `θ` is a cast whose lower horizontal is a cast (the last tensorator is then cubical). -/
theorem tensorSqL_isCast_of_eq {P P' : B} (u : P ⟶ P') {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'}
    (pc : V = Y) (hc : c = eqToHom pc) {θ : v ≫ c' ⟶ c ≫ v'} (hθ : IsCast θ) : IsCast (tensorSqL u θ) := by
  subst hc; subst pc
  obtain ⟨r, hr⟩ := hθ
  unfold tensorSqL
  rw [hr, unitorPair_eq, tensor_map₂_eqToHom_eqToHom]
  exact IsCast.comp (isCast_tensor_mapComp_cubical_fst _ _ _).symm
    (IsCast.comp (IsCast.eqToHom _) (isCast_tensor_mapComp_cubical_snd (𝟙 P) u v'))

/-- `θ ⊗ u` is a cast when `θ` is a cast whose upper horizontal is a cast (the first tensorator is then cubical). -/
theorem tensorSqR_isCast_of_eq {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'} (pc : V' = Y')
    (hc : c' = eqToHom pc) {θ : v ≫ c' ⟶ c ≫ v'} (hθ : IsCast θ) {Q Q' : B} (u : Q ⟶ Q') : IsCast (tensorSqR θ u) := by
  subst hc; subst pc
  obtain ⟨r, hr⟩ := hθ
  unfold tensorSqR
  rw [hr, unitorPair_eq, tensor_map₂_eqToHom_eqToHom]
  exact IsCast.comp (isCast_tensor_mapComp_cubical_fst v u (𝟙 Q')).symm
    (IsCast.comp (IsCast.eqToHom _) (isCast_tensor_mapComp_cubical_snd _ _ _))

/-- `tensorSqL u` respects heterogeneous equality of squares over heterogeneously equal 1-cells. -/
theorem tensorSqL_heq' {P P' : B} (u : P ⟶ P') {V V₁ Y Y₁ V' V₁' Y' Y₁' : B} (hV : V = V₁) (hY : Y = Y₁) (hV' : V' = V₁')
    (hY' : Y' = Y₁') {v : V ⟶ V'} {v₁ : V₁ ⟶ V₁'} {c : V ⟶ Y} {c₁ : V₁ ⟶ Y₁} {c' : V' ⟶ Y'} {c₁' : V₁' ⟶ Y₁'} {v' : Y ⟶ Y'}
    {v₁' : Y₁ ⟶ Y₁'} (hv : HEq v v₁) (hc : HEq c c₁) (hc' : HEq c' c₁') (hv' : HEq v' v₁') {θ : v ≫ c' ⟶ c ≫ v'}
    {θ₁ : v₁ ≫ c₁' ⟶ c₁ ≫ v₁'} (h : HEq θ θ₁) :
    HEq (tensorSqL u θ) (tensorSqL u θ₁) := by
  subst hV hY hV' hY'; cases hv; cases hc; cases hc'; cases hv'; cases h; rfl

/-- `tensorSqR _ u` respects heterogeneous equality of squares over heterogeneously equal 1-cells. -/
theorem tensorSqR_heq' {V V₁ Y Y₁ V' V₁' Y' Y₁' : B} (hV : V = V₁) (hY : Y = Y₁) (hV' : V' = V₁') (hY' : Y' = Y₁')
    {v : V ⟶ V'} {v₁ : V₁ ⟶ V₁'} {c : V ⟶ Y} {c₁ : V₁ ⟶ Y₁} {c' : V' ⟶ Y'} {c₁' : V₁' ⟶ Y₁'} {v' : Y ⟶ Y'} {v₁' : Y₁ ⟶ Y₁'}
    (hv : HEq v v₁) (hc : HEq c c₁) (hc' : HEq c' c₁') (hv' : HEq v' v₁') {θ : v ≫ c' ⟶ c ≫ v'} {θ₁ : v₁ ≫ c₁' ⟶ c₁ ≫ v₁'}
    (h : HEq θ θ₁) {Q Q' : B} (u : Q ⟶ Q') : HEq (tensorSqR θ u) (tensorSqR θ₁ u) := by
  subst hV hY hV' hY'; cases hv; cases hc; cases hc'; cases hv'; cases h; rfl

/-- `u ⊗ castSq` is the cast square of the tensored data. -/
theorem tensorSqL_castSq_heq {P P' : B} (u : P ⟶ P') {A A' C C' : B} (p : A = A') (q : C = C') {v : A ⟶ C} {v' : A' ⟶ C'}
    (h : HEq v v') :
    HEq (tensorSqL u (castSq p q h))
      (castSq (congrArg (P ⊗ ·) p) (congrArg (P' ⊗ ·) q) (heq_tensorHom' rfl rfl p q (HEq.refl u) h)) := by
  obtain ⟨r, hr⟩ := tensorSqL_isCast_of_eq u p rfl (castSq_isCast p q h)
  rw [hr]
  unfold castSq
  exact heq_eqToHom_eqToHom (by rw [id_tensorHom_eqToHom]) _ _

/-- `castSq ⊗ u` is the cast square of the tensored data. -/
theorem tensorSqR_castSq_heq {A A' C C' : B} (p : A = A') (q : C = C') {v : A ⟶ C} {v' : A' ⟶ C'} (h : HEq v v') {Q Q' : B}
    (u : Q ⟶ Q') :
    HEq (tensorSqR (castSq p q h) u)
      (castSq (congrArg (· ⊗ Q) p) (congrArg (· ⊗ Q') q) (heq_tensorHom' p q rfl rfl h (HEq.refl u))) := by
  obtain ⟨r, hr⟩ := tensorSqR_isCast_of_eq q rfl (castSq_isCast p q h) u
  rw [hr]
  unfold castSq
  exact heq_eqToHom_eqToHom (by rw [eqToHom_tensorHom_id]) _ _

/-- Pasting `u ⊗ castSq` on the left is the identity up to HEq. -/
theorem pasteSq_tensorSqL_castSq_left_heq {P P' : B} (u : P ⟶ P') {A A' C C' : B} (p : A = A') (q : C = C') {v : A ⟶ C}
    {v' : A' ⟶ C'} (h : HEq v v') {V₂ Y₂ : B} {c : P ⊗ A' ⟶ V₂} {c' : P' ⊗ C' ⟶ Y₂} {v₂ : V₂ ⟶ Y₂}
    (θ : (u ⊗ₘ v') ≫ c' ⟶ c ≫ v₂) : HEq (pasteSq (tensorSqL u (castSq p q h)) θ) θ :=
  (pasteSq_heq (id_tensorHom_eqToHom _ _) (id_tensorHom_eqToHom _ _) rfl rfl rfl (tensorSqL_castSq_heq u p q h) HEq.rfl).trans
    (pasteSq_castSq_left_heq _ _ _ θ)

/-- Pasting `u ⊗ castSq` on the right is the identity up to HEq. -/
theorem pasteSq_tensorSqL_castSq_right_heq {P P' : B} (u : P ⟶ P') {V Y : B} {v₀ : V ⟶ Y} {A A' C C' : B} {c : V ⟶ P ⊗ A}
    {c' : Y ⟶ P' ⊗ C} {v : A ⟶ C} (θ : v₀ ≫ c' ⟶ c ≫ (u ⊗ₘ v)) (p : A = A') (q : C = C') {v' : A' ⟶ C'} (h : HEq v v') :
    HEq (pasteSq θ (tensorSqL u (castSq p q h))) θ :=
  (pasteSq_heq rfl rfl rfl (id_tensorHom_eqToHom _ _) (id_tensorHom_eqToHom _ _) HEq.rfl (tensorSqL_castSq_heq u p q h)).trans
    (pasteSq_castSq_right_heq θ _ _ _)

/-- Pasting `castSq ⊗ u` on the left is the identity up to HEq. -/
theorem pasteSq_tensorSqR_castSq_left_heq {A A' C C' : B} (p : A = A') (q : C = C') {v : A ⟶ C} {v' : A' ⟶ C'} (h : HEq v v')
    {Q Q' : B} (u : Q ⟶ Q') {V₂ Y₂ : B} {c : A' ⊗ Q ⟶ V₂} {c' : C' ⊗ Q' ⟶ Y₂} {v₂ : V₂ ⟶ Y₂}
    (θ : (v' ⊗ₘ u) ≫ c' ⟶ c ≫ v₂) : HEq (pasteSq (tensorSqR (castSq p q h) u) θ) θ :=
  (pasteSq_heq (eqToHom_tensorHom_id _ _) (eqToHom_tensorHom_id _ _) rfl rfl rfl (tensorSqR_castSq_heq p q h u) HEq.rfl).trans
    (pasteSq_castSq_left_heq _ _ _ θ)

/-- Pasting `castSq ⊗ u` on the right is the identity up to HEq. -/
theorem pasteSq_tensorSqR_castSq_right_heq {V Y : B} {v₀ : V ⟶ Y} {A A' C C' : B} {Q Q' : B} {c : V ⟶ A ⊗ Q} {c' : Y ⟶ C ⊗ Q'}
    {v : A ⟶ C} (u : Q ⟶ Q') (θ : v₀ ≫ c' ⟶ c ≫ (v ⊗ₘ u)) (p : A = A') (q : C = C') {v' : A' ⟶ C'} (h : HEq v v') :
    HEq (pasteSq θ (tensorSqR (castSq p q h) u)) θ :=
  (pasteSq_heq rfl rfl rfl (eqToHom_tensorHom_id _ _) (eqToHom_tensorHom_id _ _) HEq.rfl (tensorSqR_castSq_heq p q h u)).trans
    (pasteSq_castSq_right_heq θ _ _ _)

/-! #### Nesting under strands: concatenation, the strands of a tensor word, commutation with the right whiskering -/

theorem nestL_fillL_append (X : B) (ps pre : List (Option B)) (V : B) :
    nestL (fillL X (ps ++ pre)) V = nestL (fillL X ps) (nestL (fillL X pre) V) := by
  simp only [fillL, List.map_append, nestL_append]

theorem heq_nestLHom_congr {l l' : List B} (h : l = l') {V V' : B} (c : V ⟶ V') : HEq (nestLHom l c) (nestLHom l' c) := by
  subst h; rfl

theorem nestHomL_append_heq : ∀ (ps pre : List (Option B)) {V V' : B} (v : V ⟶ V'),
    HEq (nestHomL f (ps ++ pre) v) (nestHomL f ps (nestHomL f pre v))
  | [], pre, _, _, v => HEq.rfl
  | x :: ps, pre, _, _, v => by
      rw [List.cons_append, nestHomL_cons, nestHomL_cons]
      exact heq_tensorHom' rfl rfl (nestL_fillL_append X ps pre _) (nestL_fillL_append X' ps pre _) HEq.rfl
        (nestHomL_append_heq ps pre v)

/-- Nesting a square under concatenated strands is iterated nesting (HEq). -/
theorem nestSqL_append_heq : ∀ (ps pre : List (Option B)) {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'}
    (θ : v ≫ c' ⟶ c ≫ v'), HEq (nestSqL f (ps ++ pre) θ) (nestSqL f ps (nestSqL f pre θ))
  | [], pre, _, _, _, _, _, _, _, _, θ => HEq.rfl
  | x :: ps, pre, _, _, _, _, _, _, _, _, θ => by
      rw [List.cons_append]
      show HEq (tensorSqL (atomHom f x) (nestSqL f (ps ++ pre) θ)) (tensorSqL (atomHom f x) (nestSqL f ps (nestSqL f pre θ)))
      refine tensorSqL_heq' _ (nestL_fillL_append X ps pre _) (nestL_fillL_append X ps pre _) (nestL_fillL_append X' ps pre _)
        (nestL_fillL_append X' ps pre _) (nestHomL_append_heq f ps pre _) ?_ ?_ (nestHomL_append_heq f ps pre _)
        (nestSqL_append_heq ps pre θ)
      · exact (heq_nestLHom_congr (by simp only [fillL, List.map_append]) _).trans (heq_nestLHom_append _ _ _)
      · exact (heq_nestLHom_congr (by simp only [fillL, List.map_append]) _).trans (heq_nestLHom_append _ _ _)

theorem nestL_fillL_strands_eq (X : B) (q : Obj (Option B)) (V : B) : nestL (fillL X q.strands) V = (q.fill X).eval ⊗ V := by
  rw [nestL_eq, Obj.eval_fill_eq_stackU]

/-- The strands' 1-cell nested over `v` is `q.hom f ⊗ₘ v` (HEq). -/
theorem nestHomL_strands_heq (q : Obj (Option B)) {V V' : B} (v : V ⟶ V') : HEq (nestHomL f q.strands v) (q.hom f ⊗ₘ v) :=
  (homL_tensorHom_heq_nestHomL f q.strands v).symm.trans
    (heq_tensorHom' (Obj.eval_fill_eq_stackU X q).symm (Obj.eval_fill_eq_stackU X' q).symm rfl rfl (Obj.hom_heq_homL f q).symm
      HEq.rfl)

/-- The coherence 1-cell nested under the strands of `q` is `𝟙 q.eval ⊗ₘ c` (HEq). -/
theorem nestLHom_strands_heq (X : B) (q : Obj (Option B)) {V V' : B} (c : V ⟶ V') :
    HEq (nestLHom (fillL X q.strands) c) (𝟙 (q.fill X).eval ⊗ₘ c) :=
  ((heq_nestLHom_congr (Obj.strands_fill X q).symm c).trans (heq_id_tensorHom_nestLHom (q.fill X) c).symm)

/-- **Nesting a square under the strands of a tensor word is whiskering by the word's 1-cell** (GM2 reassociation). -/
theorem nestSqL_strands_heq_tensorSqL : ∀ (p : Obj (Option B)) {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'}
    {v' : Y ⟶ Y'} (θ : v ≫ c' ⟶ c ≫ v'), HEq (nestSqL f p.strands θ) (tensorSqL (p.hom f) θ)
  | .atom x, _, _, _, _, _, _, _, _, θ => by cases x <;> exact HEq.rfl
  | .tensor p q, _, _, _, _, _, _, _, _, θ => by
      show HEq (nestSqL f (p.strands ++ q.strands) θ) (tensorSqL (p.hom f ⊗ₘ q.hom f) θ)
      refine (nestSqL_append_heq f p.strands q.strands θ).trans ?_
      refine (nestSqL_strands_heq_tensorSqL p (nestSqL f q.strands θ)).trans ?_
      refine HEq.trans ?_ (tensorSqL_tensorSqL_heq (p.hom f) (q.hom f) θ).symm
      exact tensorSqL_heq' (p.hom f) (nestL_fillL_strands_eq X q _) (nestL_fillL_strands_eq X q _) (nestL_fillL_strands_eq X' q _)
        (nestL_fillL_strands_eq X' q _) (nestHomL_strands_heq f q _) (nestLHom_strands_heq X q _) (nestLHom_strands_heq X' q _)
        (nestHomL_strands_heq f q _) (nestSqL_strands_heq_tensorSqL q θ)

theorem nestL_tensorObj_eq (l : List B) (A Q : B) : nestL l (A ⊗ Q) = nestL l A ⊗ Q := by
  rw [nestL_eq, nestL_eq, tensorObj_assoc]

theorem nestHomL_tensorHom_heq : ∀ (pre : List (Option B)) {V V' Q Q' : B} (v : V ⟶ V') (u : Q ⟶ Q'),
    HEq (nestHomL f pre (v ⊗ₘ u)) (nestHomL f pre v ⊗ₘ u)
  | [], _, _, _, _, v, u => HEq.rfl
  | x :: pre, _, _, _, _, v, u => by
      rw [nestHomL_cons, nestHomL_cons]
      refine HEq.trans ?_ (heq_tensorHom_assoc (atomHom f x) (nestHomL f pre v) u).symm
      exact heq_tensorHom' rfl rfl (nestL_tensorObj_eq _ _ _) (nestL_tensorObj_eq _ _ _) HEq.rfl (nestHomL_tensorHom_heq pre v u)

/-- Nesting commutes with the right whiskering (GM2). -/
theorem nestSqL_tensorSqR_heq : ∀ (pre : List (Option B)) {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'}
    (θ : v ≫ c' ⟶ c ≫ v') {Q Q' : B} (u : Q ⟶ Q'), HEq (nestSqL f pre (tensorSqR θ u)) (tensorSqR (nestSqL f pre θ) u)
  | [], _, _, _, _, _, _, _, _, θ, _, _, u => HEq.rfl
  | x :: pre, _, _, _, _, _, _, _, _, θ, _, _, u => by
      show HEq (tensorSqL (atomHom f x) (nestSqL f pre (tensorSqR θ u)))
        (tensorSqR (tensorSqL (atomHom f x) (nestSqL f pre θ)) u)
      refine HEq.trans ?_ (tensorSqL_tensorSqR_heq (atomHom f x) (nestSqL f pre θ) u)
      exact tensorSqL_heq' _ (nestL_tensorObj_eq _ _ _) (nestL_tensorObj_eq _ _ _) (nestL_tensorObj_eq _ _ _)
        (nestL_tensorObj_eq _ _ _) (nestHomL_tensorHom_heq f pre _ u) (heq_nestLHom_tensorHom_id _ _ _).symm
        (heq_nestLHom_tensorHom_id _ _ _).symm (nestHomL_tensorHom_heq f pre _ u) (nestSqL_tensorSqR_heq pre θ u)

/-! #### The letter under a shift of the strands below and under more strands on top -/

/-- `nestSqL` respects heterogeneous equality of squares over heterogeneously equal 1-cells. -/
theorem nestSqL_heq' (pre : List (Option B)) {V V₁ Y Y₁ V' V₁' Y' Y₁' : B} (hV : V = V₁) (hY : Y = Y₁) (hV' : V' = V₁')
    (hY' : Y' = Y₁') {v : V ⟶ V'} {v₁ : V₁ ⟶ V₁'} {c : V ⟶ Y} {c₁ : V₁ ⟶ Y₁} {c' : V' ⟶ Y'} {c₁' : V₁' ⟶ Y₁'} {v' : Y ⟶ Y'}
    {v₁' : Y₁ ⟶ Y₁'} (hv : HEq v v₁) (hc : HEq c c₁) (hc' : HEq c' c₁') (hv' : HEq v' v₁') {θ : v ≫ c' ⟶ c ≫ v'}
    {θ₁ : v₁ ≫ c₁' ⟶ c₁ ≫ v₁'} (h : HEq θ θ₁) : HEq (nestSqL f pre θ) (nestSqL f pre θ₁) := by
  subst hV hY hV' hY'; cases hv; cases hc; cases hc'; cases hv'; cases h; rfl

/-- `tensorSqR θ` respects heterogeneous equality of the whiskering 1-cell. -/
theorem tensorSqR_heq_u {V Y V' Y' : B} {v : V ⟶ V'} {c : V ⟶ Y} {c' : V' ⟶ Y'} {v' : Y ⟶ Y'} (θ : v ≫ c' ⟶ c ≫ v')
    {Q Q₁ Q' Q₁' : B} (hQ : Q = Q₁) (hQ' : Q' = Q₁') {u : Q ⟶ Q'} {u₁ : Q₁ ⟶ Q₁'} (hu : HEq u u₁) :
    HEq (tensorSqR θ u) (tensorSqR θ u₁) := by
  subst hQ hQ'; cases hu; rfl

theorem letterSrc_shift_eq (X : B) (p : Obj (Option B)) (pre Z W rest : List (Option B)) :
    stackU (fillL X (p.strands ++ pre ++ Z ++ W ++ rest)) = (p.fill X).eval ⊗ stackU (fillL X (pre ++ Z ++ W ++ rest)) := by
  rw [show p.strands ++ pre ++ Z ++ W ++ rest = p.strands ++ (pre ++ Z ++ W ++ rest) by simp only [List.append_assoc],
    stackU_fillL_append, Obj.eval_fill_eq_stackU]

theorem letterMid_shift_eq (X : B) (p : Obj (Option B)) (pre : List (Option B)) (M : B) :
    nestL (fillL X (p.strands ++ pre)) M = (p.fill X).eval ⊗ nestL (fillL X pre) M := by
  rw [nestL_fillL_append, nestL_fillL_strands_eq]

/-- The letter under more strands below is the letter whiskered on the left by their identity (HEq of 1-cells; G4's
`heq_braidStep_shift`). -/
theorem letterHom_shift_heq (X : B) (p : Obj (Option B)) (pre Z W rest : List (Option B)) :
    HEq (letterHom X (p.strands ++ pre) Z W rest) (𝟙 (p.fill X).eval ⊗ₘ letterHom X pre Z W rest) := by
  unfold letterHom
  rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom, id_tensorHom_eqToHom]
  refine heq_comp' (letterSrc_shift_eq X p pre Z W rest) (letterMid_shift_eq X p pre _) (letterSrc_shift_eq X p pre W Z rest)
    (heq_eqToHom_eqToHom' (letterSrc_shift_eq X p pre Z W rest) _ _)
    (heq_comp' (letterMid_shift_eq X p pre _) (letterMid_shift_eq X p pre _) (letterSrc_shift_eq X p pre W Z rest) ?_
      (heq_eqToHom_eqToHom' (letterMid_shift_eq X p pre _) _ _))
  exact ((heq_nestLHom_congr (by simp only [fillL, List.map_append]) _).trans
    (heq_nestLHom_append (fillL X p.strands) (fillL X pre) _)).trans (nestLHom_strands_heq X p _)

/-- The letter's square under more strands below is the square whiskered on the left by the strands' 1-cell (HEq). -/
theorem letterSq_shift_heq (p : Obj (Option B)) (pre Z W rest : List (Option B)) :
    HEq (letterSq f (p.strands ++ pre) Z W rest) (tensorSqL (p.hom f) (letterSq f pre Z W rest)) := by
  unfold letterSq
  refine HEq.trans ((pasteSq_castSq_left_heq _ _ _ _).trans ((pasteSq_castSq_right_heq _ _ _ _).trans
    ((nestSqL_append_heq f p.strands pre _).trans (nestSqL_strands_heq_tensorSqL f p _)))) ?_
  exact ((tensorSqL_pasteSq_heq _ _ _).trans ((pasteSq_tensorSqL_castSq_left_heq _ _ _ _ _).trans
    ((tensorSqL_pasteSq_heq _ _ _).trans (pasteSq_tensorSqL_castSq_right_heq _ _ _ _ _)))).symm

theorem letterRest_whiskerR_eq (X : B) (rest : List (Option B)) (q : Obj (Option B)) :
    stackU (fillL X (rest ++ q.strands)) = stackU (fillL X rest) ⊗ (q.fill X).eval := by
  rw [stackU_fillL_append, Obj.eval_fill_eq_stackU]

theorem letterSrc_whiskerR_eq (X : B) (pre Z W rest : List (Option B)) (q : Obj (Option B)) :
    stackU (fillL X (pre ++ Z ++ W ++ (rest ++ q.strands))) = stackU (fillL X (pre ++ Z ++ W ++ rest)) ⊗ (q.fill X).eval := by
  rw [← List.append_assoc, stackU_fillL_append, Obj.eval_fill_eq_stackU]

theorem letterMid_whiskerR_eq (X : B) (pre : List (Option B)) (M : B) (rest : List (Option B)) (q : Obj (Option B)) :
    nestL (fillL X pre) (M ⊗ stackU (fillL X (rest ++ q.strands))) = nestL (fillL X pre) (M ⊗ stackU (fillL X rest)) ⊗ (q.fill X).eval := by
  rw [letterRest_whiskerR_eq, nestL_tensorObj_eq, nestL_tensorObj_eq, tensorObj_assoc]

/-- The letter with more strands on top is the letter whiskered on the right by their identity (HEq of 1-cells; G4's
`heq_braidStep_whiskerR`). -/
theorem letterHom_whiskerR_heq (X : B) (pre Z W rest : List (Option B)) (q : Obj (Option B)) :
    HEq (letterHom X pre Z W (rest ++ q.strands)) (letterHom X pre Z W rest ⊗ₘ 𝟙 (q.fill X).eval) := by
  unfold letterHom
  rw [comp_tensorHom_id, comp_tensorHom_id, eqToHom_tensorHom_id, eqToHom_tensorHom_id]
  refine heq_comp' (letterSrc_whiskerR_eq X pre Z W rest q) (letterMid_whiskerR_eq X pre _ rest q)
    (letterSrc_whiskerR_eq X pre W Z rest q) (heq_eqToHom_eqToHom' (letterSrc_whiskerR_eq X pre Z W rest q) _ _)
    (heq_comp' (letterMid_whiskerR_eq X pre _ rest q) (letterMid_whiskerR_eq X pre _ rest q)
      (letterSrc_whiskerR_eq X pre W Z rest q) ?_ (heq_eqToHom_eqToHom' (letterMid_whiskerR_eq X pre _ rest q) _ _))
  refine HEq.trans ?_ (heq_nestLHom_tensorHom_id (fillL X pre)
    (BraidedMonoidalBicategory.braid (stackU (fillL X Z)) (stackU (fillL X W)) ⊗ₘ 𝟙 (stackU (fillL X rest))) (q.fill X).eval).symm
  refine heq_nestLHom' _ (by rw [letterRest_whiskerR_eq, ← tensorObj_assoc]) (by rw [letterRest_whiskerR_eq, ← tensorObj_assoc]) ?_
  refine HEq.trans ?_ (heq_tensorHom_assoc _ _ _).symm
  refine heq_tensorHom' rfl rfl (letterRest_whiskerR_eq X rest q) (letterRest_whiskerR_eq X rest q) HEq.rfl ?_
  rw [id_tensorHom_id]
  exact heq_id' (letterRest_whiskerR_eq X rest q)

/-- The letter's square with more strands on top is the square whiskered on the right by the strands' 1-cell (HEq). -/
theorem letterSq_whiskerR_heq (pre Z W rest : List (Option B)) (q : Obj (Option B)) :
    HEq (letterSq f pre Z W (rest ++ q.strands)) (tensorSqR (letterSq f pre Z W rest) (q.hom f)) := by
  unfold letterSq
  refine HEq.trans ((pasteSq_castSq_left_heq _ _ _ _).trans (pasteSq_castSq_right_heq _ _ _ _)) ?_
  refine HEq.trans ?_ ((tensorSqR_pasteSq_heq _ _ _).trans ((pasteSq_tensorSqR_castSq_left_heq _ _ _ _ _).trans
    ((tensorSqR_pasteSq_heq _ _ _).trans (pasteSq_tensorSqR_castSq_right_heq _ _ _ _ _)))).symm
  refine HEq.trans ?_ (nestSqL_tensorSqR_heq f pre _ (q.hom f))
  refine nestSqL_heq' f pre (by rw [letterRest_whiskerR_eq, ← tensorObj_assoc]) (by rw [letterRest_whiskerR_eq, ← tensorObj_assoc])
    (by rw [letterRest_whiskerR_eq, ← tensorObj_assoc]) (by rw [letterRest_whiskerR_eq, ← tensorObj_assoc]) ?_ ?_ ?_ ?_ ?_
  · exact (heq_tensorHom' rfl rfl (letterRest_whiskerR_eq X rest q) (letterRest_whiskerR_eq X' rest q) HEq.rfl
      ((homL_append_heq f rest q.strands).trans (heq_tensorHom' rfl rfl (Obj.eval_fill_eq_stackU X q).symm
        (Obj.eval_fill_eq_stackU X' q).symm HEq.rfl (Obj.hom_heq_homL f q).symm))).trans (heq_tensorHom_assoc _ _ _).symm
  · exact (heq_tensorHom' rfl rfl (letterRest_whiskerR_eq X rest q) (letterRest_whiskerR_eq X rest q) HEq.rfl
      (by rw [letterRest_whiskerR_eq, ← id_tensorHom_id])).trans (heq_tensorHom_assoc _ _ _).symm
  · exact (heq_tensorHom' rfl rfl (letterRest_whiskerR_eq X' rest q) (letterRest_whiskerR_eq X' rest q) HEq.rfl
      (by rw [letterRest_whiskerR_eq, ← id_tensorHom_id])).trans (heq_tensorHom_assoc _ _ _).symm
  · exact (heq_tensorHom' rfl rfl (letterRest_whiskerR_eq X rest q) (letterRest_whiskerR_eq X' rest q) HEq.rfl
      ((homL_append_heq f rest q.strands).trans (heq_tensorHom' rfl rfl (Obj.eval_fill_eq_stackU X q).symm
        (Obj.eval_fill_eq_stackU X' q).symm HEq.rfl (Obj.hom_heq_homL f q).symm))).trans (heq_tensorHom_assoc _ _ _).symm
  · refine HEq.trans ?_ (tensorSqR_tensorSqR_heq (braidSq f Z W) (homL f rest) (q.hom f))
    exact tensorSqR_heq_u _ (letterRest_whiskerR_eq X rest q) (letterRest_whiskerR_eq X' rest q)
      ((homL_append_heq f rest q.strands).trans (heq_tensorHom' rfl rfl (Obj.eval_fill_eq_stackU X q).symm
        (Obj.eval_fill_eq_stackU X' q).symm HEq.rfl (Obj.hom_heq_homL f q).symm))

/-! #### The structural lemmas: shift and right whiskering -/

omit [BraidedMonoidalBicategory B] in
/-- `pasteSq` respects heterogeneous equality of all its data. -/
theorem pasteSq_heq' {V V₁ V₂ Y Y₁ Y₂ W W₁ W₂ Z Z₁ Z₂ : B} (hV : V = W) (hV₁ : V₁ = W₁) (hV₂ : V₂ = W₂) (hY : Y = Z)
    (hY₁ : Y₁ = Z₁) (hY₂ : Y₂ = Z₂) {v : V ⟶ Y} {c₁ : V ⟶ V₁} {c₁' : Y ⟶ Y₁} {v₁ : V₁ ⟶ Y₁} {c₂ : V₁ ⟶ V₂} {c₂' : Y₁ ⟶ Y₂}
    {v₂ : V₂ ⟶ Y₂} {w : W ⟶ Z} {d₁ : W ⟶ W₁} {d₁' : Z ⟶ Z₁} {w₁ : W₁ ⟶ Z₁} {d₂ : W₁ ⟶ W₂} {d₂' : Z₁ ⟶ Z₂} {w₂ : W₂ ⟶ Z₂}
    (hv : HEq v w) (hc₁ : HEq c₁ d₁) (hc₁' : HEq c₁' d₁') (hv₁ : HEq v₁ w₁) (hc₂ : HEq c₂ d₂) (hc₂' : HEq c₂' d₂')
    (hv₂ : HEq v₂ w₂) {θ₁ : v ≫ c₁' ⟶ c₁ ≫ v₁} {θ₂ : v₁ ≫ c₂' ⟶ c₂ ≫ v₂} {η₁ : w ≫ d₁' ⟶ d₁ ≫ w₁} {η₂ : w₁ ≫ d₂' ⟶ d₂ ≫ w₂}
    (h₁ : HEq θ₁ η₁) (h₂ : HEq θ₂ η₂) : HEq (pasteSq θ₁ θ₂) (pasteSq η₁ η₂) := by
  subst hV hV₁ hV₂ hY hY₁ hY₂
  cases hv; cases hc₁; cases hc₁'; cases hv₁; cases hc₂; cases hc₂'; cases hv₂; cases h₁; cases h₂; rfl

/-- `transportAux_cons_of_eq` with the remaining strands named. -/
theorem transportAux_cons_of_eq' {pre Z W rest : List (Option B)} {l : List (List (Option B) × List (Option B) × List (Option B))}
    {src : List (Option B)} {t : Obj (Option B)} (hrest : src.drop (pre.length + Z.length + W.length) = rest)
    (h : src = pre ++ Z ++ W ++ rest) :
    transportAux f ((pre, Z, W) :: l) src t =
      (transportAux f l (pre ++ W ++ Z ++ rest) t).map fun x =>
        ⟨eqToHom (congrArg (fun l => stackU (fillL X l)) h) ≫ letterHom X pre Z W rest ≫ x.1,
         eqToHom (congrArg (fun l => stackU (fillL X' l)) h) ≫ letterHom X' pre Z W rest ≫ x.2.1,
         pasteSq (castSq (congrArg (fun l => stackU (fillL X l)) h) (congrArg (fun l => stackU (fillL X' l)) h)
           (homL_congr_heq f h)) (pasteSq (letterSq f pre Z W rest) x.2.2)⟩ := by
  subst hrest
  exact transportAux_cons_of_eq f h

theorem shiftSrc_eq (X : B) (p : Obj (Option B)) (src : List (Option B)) :
    stackU (fillL X (p.strands ++ src)) = (p.fill X).eval ⊗ stackU (fillL X src) := by
  rw [stackU_fillL_append, Obj.eval_fill_eq_stackU]

theorem homL_shift_heq (p : Obj (Option B)) (src : List (Option B)) : HEq (homL f (p.strands ++ src)) (p.hom f ⊗ₘ homL f src) :=
  (homL_append_heq f p.strands src).trans (heq_tensorHom' (Obj.eval_fill_eq_stackU X p).symm (Obj.eval_fill_eq_stackU X' p).symm
    rfl rfl (Obj.hom_heq_homL f p).symm HEq.rfl)

/-- **Prefixing strands to every step whiskers the canonical transport on the left** by the strands' 1-cell (when the list reaches `t`). -/
theorem transportAux_shift_of_some (p : Obj (Option B)) : ∀ {l : List (List (Option B) × List (Option B) × List (Option B))}
    {src : List (Option B)} {t : Obj (Option B)}
    {x : Σ' (c : stackU (fillL X src) ⟶ (t.fill X).eval) (c' : stackU (fillL X' src) ⟶ (t.fill X').eval), (homL f src ≫ c' ⟶ c ≫ t.hom f)},
    transportAux f l src t = some x →
    transportAux f (l.map (shiftPre p.strands)) (p.strands ++ src) (p.tensor t) =
      some ⟨eqToHom (shiftSrc_eq X p src) ≫ (𝟙 (p.fill X).eval ⊗ₘ x.1), eqToHom (shiftSrc_eq X' p src) ≫ (𝟙 (p.fill X').eval ⊗ₘ x.2.1),
        pasteSq (castSq (shiftSrc_eq X p src) (shiftSrc_eq X' p src) (homL_shift_heq f p src)) (tensorSqL (p.hom f) x.2.2)⟩
  | [], src, t, x, h => by
      by_cases hs : src = t.strands
      · rw [transportAux_nil_of_eq f hs] at h
        obtain rfl := Option.some.inj h
        subst hs
        rw [List.map_nil, transportAux_nil_of_eq f (rfl : p.strands ++ t.strands = (p.tensor t).strands)]
        congr 1
        refine transportTriple_ext f ?_ ?_ ?_
        · rw [id_tensorHom_eqToHom]
          exact eqToHom_eq_eqToHom_comp_eqToHom _ _ _
        · rw [id_tensorHom_eqToHom]
          exact eqToHom_eq_eqToHom_comp_eqToHom _ _ _
        · dsimp only
          refine isCast_heq (castSq_isCast _ _ _)
            (pasteSq_isCast (castSq_isCast _ _ _) (tensorSqL_isCast_of_eq (p.hom f) _ rfl (castSq_isCast _ _ _))) ?_
          rw [id_tensorHom_eqToHom]
          exact congrArg (fun z => homL f (p.strands ++ t.strands) ≫ z) (eqToHom_eq_eqToHom_comp_eqToHom _ _ _)
      · rw [transportAux_nil_of_ne f hs] at h
        cases h
  | (pre, Z, W) :: l, src, t, x, h => by
      by_cases hw : src = pre ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length)
      · rw [transportAux_cons_of_eq f hw] at h
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
        have hd : (p.strands ++ src).drop ((p.strands ++ pre).length + Z.length + W.length) =
            src.drop (pre.length + Z.length + W.length) := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
          congr 1
          simp
          omega
        have hw' : p.strands ++ src = (p.strands ++ pre) ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length) := by
          conv_lhs => rw [hw]
          simp only [List.append_assoc]
        rw [List.map_cons, show shiftPre p.strands (pre, Z, W) = (p.strands ++ pre, Z, W) from rfl,
          transportAux_cons_of_eq' f hd hw',
          transportAux_congr_src f _ (show (p.strands ++ pre) ++ W ++ Z ++ src.drop (pre.length + Z.length + W.length) =
            p.strands ++ (pre ++ W ++ Z ++ src.drop (pre.length + Z.length + W.length)) by simp only [List.append_assoc]),
          transportAux_shift_of_some p hy]
        simp only [Option.map_some]
        congr 1
        refine transportTriple_ext f ?_ ?_ ?_
        · rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom]
          refine (eqToHom_comp_eq_eqToHom_comp_iff_heq _ _ _ _).2 ?_
          refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
          refine heq_comp' (letterSrc_shift_eq X p pre Z W _) (letterSrc_shift_eq X p pre W Z _) rfl
            (letterHom_shift_heq X p pre Z W _) ((eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _))
        · rw [id_tensorHom_comp, id_tensorHom_comp, id_tensorHom_eqToHom]
          refine (eqToHom_comp_eq_eqToHom_comp_iff_heq _ _ _ _).2 ?_
          refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
          refine heq_comp' (letterSrc_shift_eq X' p pre Z W _) (letterSrc_shift_eq X' p pre W Z _) rfl
            (letterHom_shift_heq X' p pre Z W _) ((eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _))
        · refine HEq.trans (pasteSq_castSq_left_heq _ _ _ _) ?_
          refine HEq.trans ?_ ((pasteSq_castSq_left_heq _ _ _ _).trans ((tensorSqL_pasteSq_heq _ _ _).trans
            (pasteSq_tensorSqL_castSq_left_heq _ _ _ _ _))).symm
          refine HEq.trans ?_ (tensorSqL_pasteSq_heq _ _ _).symm
          refine pasteSq_heq' (letterSrc_shift_eq X p pre Z W _) (letterSrc_shift_eq X p pre W Z _) rfl
            (letterSrc_shift_eq X' p pre Z W _) (letterSrc_shift_eq X' p pre W Z _) rfl
            ((homL_congr_heq f (by simp only [List.append_assoc])).trans (homL_shift_heq f p _))
            (letterHom_shift_heq X p pre Z W _) (letterHom_shift_heq X' p pre Z W _)
            ((homL_congr_heq f (by simp only [List.append_assoc])).trans (homL_shift_heq f p _))
            ((eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _)) ((eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _)) HEq.rfl
            (letterSq_shift_heq f p pre Z W _) ((pasteSq_castSq_left_heq _ _ _ _).trans (pasteSq_castSq_left_heq _ _ _ _))
      · rw [transportAux_cons_of_ne f hw] at h
        cases h

theorem homL_whiskerR_heq (src : List (Option B)) (q : Obj (Option B)) :
    HEq (homL f (src ++ q.strands)) (homL f src ⊗ₘ q.hom f) :=
  (homL_append_heq f src q.strands).trans (heq_tensorHom' rfl rfl (Obj.eval_fill_eq_stackU X q).symm
    (Obj.eval_fill_eq_stackU X' q).symm HEq.rfl (Obj.hom_heq_homL f q).symm)

/-- **Appending strands on top whiskers the canonical transport on the right** by the strands' 1-cell (when the list reaches `t`). -/
theorem transportAux_whiskerR_of_some (q : Obj (Option B)) : ∀ {l : List (List (Option B) × List (Option B) × List (Option B))}
    {src : List (Option B)} {t : Obj (Option B)}
    {x : Σ' (c : stackU (fillL X src) ⟶ (t.fill X).eval) (c' : stackU (fillL X' src) ⟶ (t.fill X').eval), (homL f src ≫ c' ⟶ c ≫ t.hom f)},
    transportAux f l src t = some x →
    transportAux f l (src ++ q.strands) (t.tensor q) =
      some ⟨eqToHom (letterRest_whiskerR_eq X src q) ≫ (x.1 ⊗ₘ 𝟙 (q.fill X).eval),
        eqToHom (letterRest_whiskerR_eq X' src q) ≫ (x.2.1 ⊗ₘ 𝟙 (q.fill X').eval),
        pasteSq (castSq (letterRest_whiskerR_eq X src q) (letterRest_whiskerR_eq X' src q) (homL_whiskerR_heq f src q))
          (tensorSqR x.2.2 (q.hom f))⟩
  | [], src, t, x, h => by
      by_cases hs : src = t.strands
      · rw [transportAux_nil_of_eq f hs] at h
        obtain rfl := Option.some.inj h
        subst hs
        rw [transportAux_nil_of_eq f (rfl : t.strands ++ q.strands = (t.tensor q).strands)]
        congr 1
        refine transportTriple_ext f ?_ ?_ ?_
        · rw [eqToHom_tensorHom_id]
          exact eqToHom_eq_eqToHom_comp_eqToHom _ _ _
        · rw [eqToHom_tensorHom_id]
          exact eqToHom_eq_eqToHom_comp_eqToHom _ _ _
        · dsimp only
          refine isCast_heq (castSq_isCast _ _ _)
            (pasteSq_isCast (castSq_isCast _ _ _) (tensorSqR_isCast_of_eq _ rfl (castSq_isCast _ _ _) (q.hom f))) ?_
          rw [eqToHom_tensorHom_id]
          exact congrArg (fun z => homL f (t.strands ++ q.strands) ≫ z) (eqToHom_eq_eqToHom_comp_eqToHom _ _ _)
      · rw [transportAux_nil_of_ne f hs] at h
        cases h
  | (pre, Z, W) :: l, src, t, x, h => by
      by_cases hw : src = pre ++ Z ++ W ++ src.drop (pre.length + Z.length + W.length)
      · rw [transportAux_cons_of_eq f hw] at h
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
        have hd : (src ++ q.strands).drop (pre.length + Z.length + W.length) =
            src.drop (pre.length + Z.length + W.length) ++ q.strands := by
          apply List.drop_append_of_le_length
          rw [hw]; simp; omega
        have hw' : src ++ q.strands = pre ++ Z ++ W ++ (src.drop (pre.length + Z.length + W.length) ++ q.strands) := by
          conv_lhs => rw [hw]
          simp only [List.append_assoc]
        rw [transportAux_cons_of_eq' f hd hw',
          transportAux_congr_src f _ (show pre ++ W ++ Z ++ (src.drop (pre.length + Z.length + W.length) ++ q.strands) =
            (pre ++ W ++ Z ++ src.drop (pre.length + Z.length + W.length)) ++ q.strands by simp only [List.append_assoc]),
          transportAux_whiskerR_of_some q hy]
        simp only [Option.map_some]
        congr 1
        refine transportTriple_ext f ?_ ?_ ?_
        · rw [comp_tensorHom_id, comp_tensorHom_id, eqToHom_tensorHom_id]
          refine (eqToHom_comp_eq_eqToHom_comp_iff_heq _ _ _ _).2 ?_
          refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
          refine heq_comp' (letterSrc_whiskerR_eq X pre Z W _ q) (letterSrc_whiskerR_eq X pre W Z _ q) rfl
            (letterHom_whiskerR_heq X pre Z W _ q) ((eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _))
        · rw [comp_tensorHom_id, comp_tensorHom_id, eqToHom_tensorHom_id]
          refine (eqToHom_comp_eq_eqToHom_comp_iff_heq _ _ _ _).2 ?_
          refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
          refine heq_comp' (letterSrc_whiskerR_eq X' pre Z W _ q) (letterSrc_whiskerR_eq X' pre W Z _ q) rfl
            (letterHom_whiskerR_heq X' pre Z W _ q) ((eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _))
        · refine HEq.trans (pasteSq_castSq_left_heq _ _ _ _) ?_
          refine HEq.trans ?_ ((pasteSq_castSq_left_heq _ _ _ _).trans ((tensorSqR_pasteSq_heq _ _ _).trans
            (pasteSq_tensorSqR_castSq_left_heq _ _ _ _ _))).symm
          refine HEq.trans ?_ (tensorSqR_pasteSq_heq _ _ _).symm
          refine pasteSq_heq' (letterSrc_whiskerR_eq X pre Z W _ q) (letterSrc_whiskerR_eq X pre W Z _ q) rfl
            (letterSrc_whiskerR_eq X' pre Z W _ q) (letterSrc_whiskerR_eq X' pre W Z _ q) rfl
            ((homL_congr_heq f (by simp only [List.append_assoc])).trans (homL_whiskerR_heq f _ q))
            (letterHom_whiskerR_heq X pre Z W _ q) (letterHom_whiskerR_heq X' pre Z W _ q)
            ((homL_congr_heq f (by simp only [List.append_assoc])).trans (homL_whiskerR_heq f _ q))
            ((eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _)) ((eqToHom_comp_heq _ _).trans (eqToHom_comp_heq _ _)) HEq.rfl
            (letterSq_whiskerR_heq f pre Z W _ q) ((pasteSq_castSq_left_heq _ _ _ _).trans (pasteSq_castSq_left_heq _ _ _ _))
      · rw [transportAux_cons_of_ne f hw] at h
        cases h

end Structural


/-! ### The canonical transport of a word is its transport -/

section Canonical

omit [Bicategory B] [BraidedMonoidalBicategory B] in
/-- The braidings below a prefix are the braidings shifted by it (instance-free form of G4's `Word.braidsAux_eq_map`). -/
theorem Word.braidsAux_eq_map_shiftPre : ∀ {s t : Obj B} (w : Word s t) (pre : List B), w.braidsAux pre = w.braids.map (shiftPre pre)
  | _, _, .id _, _ => rfl
  | _, _, .assoc _ _ _, _ => rfl
  | _, _, .assocInv _ _ _, _ => rfl
  | _, _, .braid s t, pre => by simp [Word.braidsAux, shiftPre]
  | _, _, .comp g k, pre => by
      show g.braidsAux pre ++ k.braidsAux pre = (g.braidsAux [] ++ k.braidsAux []).map (shiftPre pre)
      rw [List.map_append, Word.braidsAux_eq_map_shiftPre g pre, Word.braidsAux_eq_map_shiftPre k pre]
  | _, _, .whiskerL p g, pre => by
      show g.braidsAux (pre ++ p.strands) = (g.braidsAux ([] ++ p.strands)).map (shiftPre pre)
      rw [List.nil_append, Word.braidsAux_eq_map_shiftPre g (pre ++ p.strands), Word.braidsAux_eq_map_shiftPre g p.strands,
        List.map_map]
      refine List.map_congr_left fun x _ => ?_
      obtain ⟨a, b, c⟩ := x
      simp [shiftPre, List.append_assoc]
  | _, _, .whiskerR g _, pre => Word.braidsAux_eq_map_shiftPre g pre

variable {X X' : B} (f : X ⟶ X')

/-- Injectivity of the triples of `transportAux`. -/
theorem transportTriple_inj {src : List (Option B)} {t : Obj (Option B)} {c₁ c₂ : stackU (fillL X src) ⟶ (t.fill X).eval}
    {c₁' c₂' : stackU (fillL X' src) ⟶ (t.fill X').eval} {θ₁ : homL f src ≫ c₁' ⟶ c₁ ≫ t.hom f}
    {θ₂ : homL f src ≫ c₂' ⟶ c₂ ≫ t.hom f}
    (h : (⟨c₁, c₁', θ₁⟩ : Σ' (c : stackU (fillL X src) ⟶ (t.fill X).eval) (c' : stackU (fillL X' src) ⟶ (t.fill X').eval),
      (homL f src ≫ c' ⟶ c ≫ t.hom f)) = ⟨c₂, c₂', θ₂⟩) : c₁ = c₂ ∧ c₁' = c₂' ∧ HEq θ₁ θ₂ := by
  obtain ⟨rfl, h₂⟩ := PSigma.mk.inj h
  obtain ⟨rfl, h₃⟩ := PSigma.mk.inj (eq_of_heq h₂)
  exact ⟨rfl, rfl, h₃⟩

/-- `braidNat` respects heterogeneous equality of its 1-cells. -/
theorem braidNat_hom_heq {X₀ X₁ X₀' X₁' Y₀ Y₁ Y₀' Y₁' : B} (hX : X₀ = X₁) (hX' : X₀' = X₁') (hY : Y₀ = Y₁) (hY' : Y₀' = Y₁')
    {g : X₀ ⟶ X₀'} {g₁ : X₁ ⟶ X₁'} {k : Y₀ ⟶ Y₀'} {k₁ : Y₁ ⟶ Y₁'} (hg : HEq g g₁) (hk : HEq k k₁) :
    HEq (braidNat g k).hom (braidNat g₁ k₁).hom := by
  subst hX hX' hY hY'; cases hg; cases hk; rfl

/-- **The canonical transport of a word's braidings is the word's transport** (up to the source casts): the 2-cell analogue of G4's
`Word.canonicalAux_braids`. -/
theorem Word.transport_canonical : ∀ {s t : Obj (Option B)} (w : Word s t),
    transportAux f w.braids s.strands t =
      some ⟨eqToHom (Obj.eval_fill_eq_stackU X s).symm ≫ (w.fill X).eval,
        eqToHom (Obj.eval_fill_eq_stackU X' s).symm ≫ (w.fill X').eval,
        pasteSq (castSq (Obj.eval_fill_eq_stackU X s).symm (Obj.eval_fill_eq_stackU X' s).symm (Obj.hom_heq_homL f s).symm)
          (Word.transport f w).hom⟩
  | _, _, .id s => by
      rw [show (Word.id s).braids = [] from rfl, transportAux_nil_of_eq f rfl]
      congr 1
      refine transportTriple_ext f ?_ ?_ ?_
      · show eqToHom _ = eqToHom _ ≫ 𝟙 _
        rw [Category.comp_id]
      · show eqToHom _ = eqToHom _ ≫ 𝟙 _
        rw [Category.comp_id]
      · refine isCast_heq (castSq_isCast _ _ _) (pasteSq_isCast (castSq_isCast _ _ _) (unitorPair_isCast (s.hom f))) ?_
        show homL f s.strands ≫ eqToHom _ = homL f s.strands ≫ (eqToHom _ ≫ 𝟙 _)
        rw [Category.comp_id]
  | _, _, .assoc s t r => by
      rw [show (Word.assoc s t r).braids = [] from rfl, transportAux_nil_of_eq f
        (show ((s.tensor t).tensor r).strands = (s.tensor (t.tensor r)).strands by simp only [Obj.strands, List.append_assoc])]
      congr 1
      refine transportTriple_ext f ?_ ?_ ?_
      · show eqToHom _ = eqToHom _ ≫ MonoidalBicategory.assoc _ _ _
        rw [assoc_eqToHom]
        exact eqToHom_eq_eqToHom_comp_eqToHom _ _ _
      · show eqToHom _ = eqToHom _ ≫ MonoidalBicategory.assoc _ _ _
        rw [assoc_eqToHom]
        exact eqToHom_eq_eqToHom_comp_eqToHom _ _ _
      · refine isCast_heq (castSq_isCast _ _ _) (pasteSq_isCast (castSq_isCast _ _ _) (isCast_assocNat _ _ _)) ?_
        show homL f _ ≫ eqToHom _ = homL f _ ≫ (eqToHom _ ≫ MonoidalBicategory.assoc _ _ _)
        rw [assoc_eqToHom]
        exact congrArg (fun z => homL f _ ≫ z) (eqToHom_eq_eqToHom_comp_eqToHom _ _ _)
  | _, _, .assocInv s t r => by
      rw [show (Word.assocInv s t r).braids = [] from rfl, transportAux_nil_of_eq f
        (show (s.tensor (t.tensor r)).strands = ((s.tensor t).tensor r).strands by simp only [Obj.strands, List.append_assoc])]
      congr 1
      refine transportTriple_ext f ?_ ?_ ?_
      · show eqToHom _ = eqToHom _ ≫ MonoidalBicategory.assocInv _ _ _
        rw [assocInv_eqToHom]
        exact eqToHom_eq_eqToHom_comp_eqToHom _ _ _
      · show eqToHom _ = eqToHom _ ≫ MonoidalBicategory.assocInv _ _ _
        rw [assocInv_eqToHom]
        exact eqToHom_eq_eqToHom_comp_eqToHom _ _ _
      · refine isCast_heq (castSq_isCast _ _ _) (pasteSq_isCast (castSq_isCast _ _ _) (isCast_assocInvNat _ _ _)) ?_
        show homL f _ ≫ eqToHom _ = homL f _ ≫ (eqToHom _ ≫ MonoidalBicategory.assocInv _ _ _)
        rw [assocInv_eqToHom]
        exact congrArg (fun z => homL f _ ≫ z) (eqToHom_eq_eqToHom_comp_eqToHom _ _ _)
  | _, _, .braid s t => by
      have h₀ : [] ++ t.strands ++ s.strands ++ [] = (t.tensor s).strands := by simp [Obj.strands]
      rw [show (Word.braid s t).braids = [([], s.strands, t.strands)] from rfl,
        transportAux_cons_of_eq' f (rest := []) (by simp [Obj.strands]) (by simp [Obj.strands]), transportAux_nil_of_eq f h₀,
        Option.map_some]
      congr 1
      refine transportTriple_ext f ?_ ?_ ?_
      · show _ = eqToHom _ ≫ BraidedMonoidalBicategory.braid (s.fill X).eval (t.fill X).eval
        unfold letterHom
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        refine (eqToHom_comp_eq_eqToHom_comp_iff_heq _ _ _ _).2 ?_
        refine (comp_eqToHom_heq _ _).trans ?_
        exact (heq_tensorHom_id_unit _).trans (heq_braid' (Obj.eval_fill_eq_stackU X s).symm (Obj.eval_fill_eq_stackU X t).symm)
      · show _ = eqToHom _ ≫ BraidedMonoidalBicategory.braid (s.fill X').eval (t.fill X').eval
        unfold letterHom
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        refine (eqToHom_comp_eq_eqToHom_comp_iff_heq _ _ _ _).2 ?_
        refine (comp_eqToHom_heq _ _).trans ?_
        exact (heq_tensorHom_id_unit _).trans (heq_braid' (Obj.eval_fill_eq_stackU X' s).symm (Obj.eval_fill_eq_stackU X' t).symm)
      · refine HEq.trans (pasteSq_castSq_left_heq _ _ _ _) ?_
        refine HEq.trans (pasteSq_castSq_right_heq (letterSq f [] s.strands t.strands []) (stackU_fillL_eq_eval h₀ X)
          (stackU_fillL_eq_eval h₀ X') (homL_heq_hom f h₀)) ?_
        refine HEq.trans ?_ (pasteSq_castSq_left_heq _ _ _ _).symm
        unfold letterSq
        refine HEq.trans (pasteSq_castSq_left_heq _ _ _ _) ?_
        refine HEq.trans (pasteSq_castSq_right_heq _ _ _ _) ?_
        show HEq (tensorSqR (braidSq f s.strands t.strands) (𝟙 (unitObj B))) (braidNat (s.hom f) (t.hom f)).hom
        refine (tensorSqR_unit_heq _).trans ?_
        exact braidNat_hom_heq (Obj.eval_fill_eq_stackU X s).symm (Obj.eval_fill_eq_stackU X' s).symm
          (Obj.eval_fill_eq_stackU X t).symm (Obj.eval_fill_eq_stackU X' t).symm (Obj.hom_heq_homL f s).symm
          (Obj.hom_heq_homL f t).symm
  | _, _, .comp g k => by
      rw [show (g.comp k).braids = g.braids ++ k.braids from rfl, transportAux_append_of_some f (Word.transport_canonical g) _,
        Word.transport_canonical k, Option.map_some]
      congr 1
      refine transportTriple_ext f ?_ ?_ ?_
      · show (eqToHom _ ≫ (g.fill X).eval) ≫ eqToHom _ ≫ (eqToHom _ ≫ (k.fill X).eval) =
          eqToHom _ ≫ ((g.fill X).eval ≫ (k.fill X).eval)
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      · show (eqToHom _ ≫ (g.fill X').eval) ≫ eqToHom _ ≫ (eqToHom _ ≫ (k.fill X').eval) =
          eqToHom _ ≫ ((g.fill X').eval ≫ (k.fill X').eval)
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      · show HEq (pasteSq (pasteSq _ (Word.transport f g).hom) (pasteSq _ (pasteSq _ (Word.transport f k).hom)))
          (pasteSq _ (pasteSq (Word.transport f g).hom (Word.transport f k).hom))
        refine (pasteSq_assoc_heq _ _ _).trans ?_
        refine (pasteSq_castSq_left_heq _ _ _ _).trans ?_
        refine HEq.trans ?_ (pasteSq_castSq_left_heq _ _ _ _).symm
        refine pasteSq_heq rfl rfl rfl ?_ ?_ HEq.rfl ((pasteSq_castSq_left_heq _ _ _ _).trans (pasteSq_castSq_left_heq _ _ _ _))
        · simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        · simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  | _, _, .whiskerL p g => by
      rw [show (Word.whiskerL p g).braids = g.braidsAux p.strands from rfl, Word.braidsAux_eq_map_shiftPre]
      erw [transportAux_shift_of_some f p (Word.transport_canonical g)]
      congr 1
      refine transportTriple_ext f ?_ ?_ ?_
      · show eqToHom _ ≫ (𝟙 (p.fill X).eval ⊗ₘ (eqToHom _ ≫ (g.fill X).eval)) = eqToHom _ ≫ (𝟙 (p.fill X).eval ⊗ₘ (g.fill X).eval)
        rw [id_tensorHom_comp, id_tensorHom_eqToHom, ← Category.assoc, eqToHom_trans]
      · show eqToHom _ ≫ (𝟙 (p.fill X').eval ⊗ₘ (eqToHom _ ≫ (g.fill X').eval)) =
          eqToHom _ ≫ (𝟙 (p.fill X').eval ⊗ₘ (g.fill X').eval)
        rw [id_tensorHom_comp, id_tensorHom_eqToHom, ← Category.assoc, eqToHom_trans]
      · show HEq (pasteSq _ (tensorSqL (p.hom f) (pasteSq _ (Word.transport f g).hom)))
          (pasteSq _ (tensorSqL (p.hom f) (Word.transport f g).hom))
        exact ((pasteSq_castSq_left_heq _ _ _ _).trans ((tensorSqL_pasteSq_heq _ _ _).trans
          (pasteSq_tensorSqL_castSq_left_heq _ _ _ _ _))).trans (pasteSq_castSq_left_heq _ _ _ _).symm
  | _, _, .whiskerR g q => by
      rw [show (Word.whiskerR g q).braids = g.braids from rfl]
      erw [transportAux_whiskerR_of_some f q (Word.transport_canonical g)]
      congr 1
      refine transportTriple_ext f ?_ ?_ ?_
      · show eqToHom _ ≫ ((eqToHom _ ≫ (g.fill X).eval) ⊗ₘ 𝟙 (q.fill X).eval) = eqToHom _ ≫ ((g.fill X).eval ⊗ₘ 𝟙 (q.fill X).eval)
        rw [comp_tensorHom_id, eqToHom_tensorHom_id, ← Category.assoc, eqToHom_trans]
      · show eqToHom _ ≫ ((eqToHom _ ≫ (g.fill X').eval) ⊗ₘ 𝟙 (q.fill X').eval) =
          eqToHom _ ≫ ((g.fill X').eval ⊗ₘ 𝟙 (q.fill X').eval)
        rw [comp_tensorHom_id, eqToHom_tensorHom_id, ← Category.assoc, eqToHom_trans]
      · show HEq (pasteSq _ (tensorSqR (pasteSq _ (Word.transport f g).hom) (q.hom f)))
          (pasteSq _ (tensorSqR (Word.transport f g).hom (q.hom f)))
        exact ((pasteSq_castSq_left_heq _ _ _ _).trans ((tensorSqR_pasteSq_heq _ _ _).trans
          (pasteSq_tensorSqR_castSq_left_heq _ _ _ _ _))).trans (pasteSq_castSq_left_heq _ _ _ _).symm


/-- **The transport of a template depends only on its positioned braidings**: two templates with the same braidings have
heterogeneously equal transports (both are the canonical transport of the braidings, up to the source casts). -/
theorem Word.transport_heq_of_braids_eq {s t : Obj (Option B)} (w₁ w₂ : Word s t) (h : w₁.braids = w₂.braids) :
    HEq (Word.transport f w₁).hom (Word.transport f w₂).hom := by
  have h₁ := Word.transport_canonical f w₁
  have h₂ := Word.transport_canonical f w₂
  rw [h, h₂] at h₁
  obtain ⟨-, -, hΘ⟩ := transportTriple_inj f (Option.some.inj h₁)
  exact (pasteSq_castSq_left_heq (Obj.eval_fill_eq_stackU X s).symm (Obj.eval_fill_eq_stackU X' s).symm
    (Obj.hom_heq_homL f s).symm (Word.transport f w₁).hom).symm.trans
    (hΘ.symm.trans (pasteSq_castSq_left_heq (Obj.eval_fill_eq_stackU X s).symm (Obj.eval_fill_eq_stackU X' s).symm
      (Obj.hom_heq_homL f s).symm (Word.transport f w₂).hom))

end Canonical

end Cattrace.BraidedMonoidalBicategory
