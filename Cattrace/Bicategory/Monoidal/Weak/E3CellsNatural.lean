import Cattrace.Bicategory.Monoidal.Weak.E3CellsEval
import Cattrace.Bicategory.Monoidal.Weak.E3CellsNaturalSquares

/-!
# Every genuine (E3) cell is natural in the 1-cell on a strand

DAG node `lem_e3_bookkeeping_cell_natural` (G4 hand P4, 2026-11-14): the weak replacement of the cast argument
`Word.transport_isCast` + `IsCast.ext` by which `lem_3_fold_braid_compat` step 9 proved the naturality of `Ξ`, `Ξ'` under the
quasistrict ruling (`ThreeFoldBraidCompat/TransportCast.lean`, `tenStrandBraidCompat_natural`). For templates `w₁ w₂ : Word s t`
over `Option B` (words with holes, `ThreeFoldBraidCompat.Syntax`), a genuine cell `c : E3Cell w₁ w₂` (`Weak.E3Cells`) and a
1-cell `f : X ⟶ X'` of `B`, the square of 2-cells

  `(s.hom f) ◁ ((c.fill X').eval).hom ≫ (Word.transport f w₂).hom = (Word.transport f w₁).hom ≫ ((c.fill X).eval).hom ▷ (t.hom f)`

commutes (`E3Cell.eval_natural`): a bookkeeping cell written for a template commutes with carrying any 1-cell along the strands
of the holes (`Obj.hom f` puts `f` on every hole and identities on the other strands; `Word.transport f w` is the pseudonaturality
2-cell of the word, Syntax.lean l. 136-160). Source: Theorem 6.18's proof, line 1272 ("the small regions commute by naturality"),
made explicit for the (E3) cells of the fully weak reading; Stay, `ccb.tex`: the modification axioms of the unit and counit of a
pseudonatural adjoint equivalence (l. 624-631), of the pentagonator π (l. 703-720); Mathlib's `StrongTrans.naturality_naturality`,
`naturality_comp` and `Modification.naturality`.

Proof: structural recursion on the cell, one lemma per generator (`E3Cell.eval_natural_<generator>`), each the instance of a brick
of `Weak.E3CellsNaturalSquares` at the generator's structure cell:
* the closure operations `refl`, `symm`, `trans`, `compL`, `compR`, `whiskerL`, `whiskerR`: `sq_symm`, `sq_trans`,
  `sqComp_natural_left/right`, `pfSquare_natural` at `⊗`, with the induction hypothesis;
* `idComp`, `compId`, `compAssoc`: the unitors and associator of `B` commute with every square (`sqComp_lunitor`,
  `sqComp_runitor`, `sqComp_assoc`; Mathlib's `bicategory` coherence);
* `whiskerLId`, `whiskerRId` (the unit constraint `ι`): `pfSquare_unitor` at `⊗` (`map₂_left/right_unitor`);
* `whiskerLComp`, `whiskerRComp` (the tensorator `χ` at a composite): `pfSquare_sqComp` at `⊗` (`map₂_associator`);
* `interchange` (the interchanger of two blocks): `pfSquare_sqComp` twice and `pfSquare_natural`, the components being the
  unitor pairs commuting with the two squares (`sqComp_unitorPair_left/right`);
* `assocUnit`, `assocCounit`: the modification axiom (`Modification.naturality`) of the unit and counit of the adjoint
  equivalence `a ⊣ a•` at the 1-cell on the strands;
* `pentagon`: the modification axiom `pentagonator_naturality` of `π` (`def_monoidal_bicategory_weak`);
* `assocNatL/M/R`, `assocInvNatL/M/R`, `braidNatL/R`: the square brick `transSquare` of the strong transformations `a`, `a•`,
  `b` (`naturality_comp` at the two composites, `naturality_naturality` at the transport of the generator's word on the product
  bicategory), with `pfSquare_unitor(_inv)` for the unit constraint the `L`/`R` generators carry on the identity arguments.

Stated over `[BraidedMonoidalBicategoryStructWeak B]` (the binder of `E3Cell.eval`): nothing of the hexagon modifications, the
syllepsis or any axiom beyond the pseudonaturality and modification axioms of the data is used. Users: `lem_3_fold_braid_compat_weak`
step 4 and the composite twins' step 7 read it through the class hierarchy.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.E3Natural

section Transport

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B] {X X' : B} (f : X ⟶ X')

/-! ### `Word.transport` through the square calculus (each clause by `rfl`) -/

theorem Word.transport_hom_id (s : Obj (Option B)) :
    (Word.transport f (Word.id s)).hom = (ρ_ (s.hom f)).hom ≫ (λ_ (s.hom f)).inv := rfl

theorem Word.transport_hom_assoc (s t r : Obj (Option B)) :
    (Word.transport f (Word.assoc s t r)).hom = (assocNat (s.hom f) (t.hom f) (r.hom f)).hom := rfl

theorem Word.transport_hom_assocInv (s t r : Obj (Option B)) :
    (Word.transport f (Word.assocInv s t r)).hom = (assocInvNat (s.hom f) (t.hom f) (r.hom f)).hom := rfl

theorem Word.transport_hom_braid (s t : Obj (Option B)) :
    (Word.transport f (Word.braid s t)).hom = (braidNat (s.hom f) (t.hom f)).hom := rfl

theorem Word.transport_hom_comp {s t r : Obj (Option B)} (g : Word s t) (h : Word t r) :
    (Word.transport f (g.comp h)).hom = sqComp (Word.transport f g).hom (Word.transport f h).hom := rfl

theorem Word.transport_hom_whiskerL (p : Obj (Option B)) {s t : Obj (Option B)} (g : Word s t) :
    (Word.transport f (Word.whiskerL p g)).hom =
      pfSquare (tensorFun B) (a := p.hom f ×ₘ s.hom f) (b := 𝟙 (p.fill X).eval ×ₘ (g.fill X).eval)
        (b' := 𝟙 (p.fill X').eval ×ₘ (g.fill X').eval) (a' := p.hom f ×ₘ t.hom f)
        (((ρ_ (p.hom f)).hom ≫ (λ_ (p.hom f)).inv) ×ₘ (Word.transport f g).hom) := rfl

theorem Word.transport_hom_whiskerR {s t : Obj (Option B)} (g : Word s t) (q : Obj (Option B)) :
    (Word.transport f (Word.whiskerR g q)).hom =
      pfSquare (tensorFun B) (a := s.hom f ×ₘ q.hom f) (b := (g.fill X).eval ×ₘ 𝟙 (q.fill X).eval)
        (b' := (g.fill X').eval ×ₘ 𝟙 (q.fill X').eval) (a' := t.hom f ×ₘ q.hom f)
        ((Word.transport f g).hom ×ₘ ((ρ_ (q.hom f)).hom ≫ (λ_ (q.hom f)).inv)) := rfl

end Transport

section Endpoints

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-! ### The endpoint pseudofunctors of `a` and `b` on squares -/

/-- A square of `B × B × B` under `⊗ ∘ (⊗ × 1)`: the tensor square of the tensor square of the first two components with
the third. -/
theorem assocSource_pfSquare {x₁ x₁' y₁ y₁' x₂ x₂' y₂ y₂' x₃ x₃' y₃ y₃' : B} {a₁ : x₁ ⟶ x₁'} {b₁ : x₁ ⟶ y₁}
    {b₁' : x₁' ⟶ y₁'} {a₁' : y₁ ⟶ y₁'} (S₁ : a₁ ≫ b₁' ⟶ b₁ ≫ a₁') {a₂ : x₂ ⟶ x₂'} {b₂ : x₂ ⟶ y₂} {b₂' : x₂' ⟶ y₂'}
    {a₂' : y₂ ⟶ y₂'} (S₂ : a₂ ≫ b₂' ⟶ b₂ ≫ a₂') {a₃ : x₃ ⟶ x₃'} {b₃ : x₃ ⟶ y₃} {b₃' : x₃' ⟶ y₃'} {a₃' : y₃ ⟶ y₃'}
    (S₃ : a₃ ≫ b₃' ⟶ b₃ ≫ a₃') :
    pfSquare (assocSource B (tensorFun B)) (a := a₁ ×ₘ (a₂ ×ₘ a₃)) (b := b₁ ×ₘ (b₂ ×ₘ b₃)) (b' := b₁' ×ₘ (b₂' ×ₘ b₃'))
        (a' := a₁' ×ₘ (a₂' ×ₘ a₃')) (S₁ ×ₘ (S₂ ×ₘ S₃)) =
      pfSquare (tensorFun B) (a := (a₁ ⊗ₘ a₂) ×ₘ a₃) (b := (b₁ ⊗ₘ b₂) ×ₘ b₃) (b' := (b₁' ⊗ₘ b₂') ×ₘ b₃')
        (a' := (a₁' ⊗ₘ a₂') ×ₘ a₃')
        (pfSquare (tensorFun B) (a := a₁ ×ₘ a₂) (b := b₁ ×ₘ b₂) (b' := b₁' ×ₘ b₂') (a' := a₁' ×ₘ a₂') (S₁ ×ₘ S₂) ×ₘ S₃) := by
  rw [pfSquare_comp, pfSquare_comp]
  have e : pfSquare (prodAssocInv B).toPseudofunctor (a := a₁ ×ₘ (a₂ ×ₘ a₃)) (b := b₁ ×ₘ (b₂ ×ₘ b₃))
      (b' := b₁' ×ₘ (b₂' ×ₘ b₃')) (a' := a₁' ×ₘ (a₂' ×ₘ a₃')) (S₁ ×ₘ (S₂ ×ₘ S₃)) =
      ((S₁ ×ₘ S₂) ×ₘ S₃ : ((a₁ ×ₘ a₂) ×ₘ a₃) ≫ ((b₁' ×ₘ b₂') ×ₘ b₃') ⟶ ((b₁ ×ₘ b₂) ×ₘ b₃) ≫ ((a₁' ×ₘ a₂') ×ₘ a₃')) := by
    change 𝟙 _ ≫ ((S₁ ×ₘ S₂) ×ₘ S₃ : ((a₁ ×ₘ a₂) ×ₘ a₃) ≫ ((b₁' ×ₘ b₂') ×ₘ b₃') ⟶ ((b₁ ×ₘ b₂) ×ₘ b₃) ≫
      ((a₁' ×ₘ a₂') ×ₘ a₃')) ≫ 𝟙 _ = _
    simp
  show pfSquare (tensorFun B) (pfSquare ((tensorFun B).prod (Pseudofunctor.id B)) (a := (a₁ ×ₘ a₂) ×ₘ a₃)
      (b := (b₁ ×ₘ b₂) ×ₘ b₃) (b' := (b₁' ×ₘ b₂') ×ₘ b₃') (a' := (a₁' ×ₘ a₂') ×ₘ a₃')
      (pfSquare (prodAssocInv B).toPseudofunctor (a := a₁ ×ₘ (a₂ ×ₘ a₃)) (b := b₁ ×ₘ (b₂ ×ₘ b₃))
        (b' := b₁' ×ₘ (b₂' ×ₘ b₃')) (a' := a₁' ×ₘ (a₂' ×ₘ a₃')) (S₁ ×ₘ (S₂ ×ₘ S₃)))) = _
  rw [e, pfSquare_prod, pfSquare_id]
  rfl

/-- A square of `B × B × B` under `⊗ ∘ (1 × ⊗)`: the tensor square of the first component with the tensor square of the
last two. -/
theorem assocTarget_pfSquare {x₁ x₁' y₁ y₁' x₂ x₂' y₂ y₂' x₃ x₃' y₃ y₃' : B} {a₁ : x₁ ⟶ x₁'} {b₁ : x₁ ⟶ y₁}
    {b₁' : x₁' ⟶ y₁'} {a₁' : y₁ ⟶ y₁'} (S₁ : a₁ ≫ b₁' ⟶ b₁ ≫ a₁') {a₂ : x₂ ⟶ x₂'} {b₂ : x₂ ⟶ y₂} {b₂' : x₂' ⟶ y₂'}
    {a₂' : y₂ ⟶ y₂'} (S₂ : a₂ ≫ b₂' ⟶ b₂ ≫ a₂') {a₃ : x₃ ⟶ x₃'} {b₃ : x₃ ⟶ y₃} {b₃' : x₃' ⟶ y₃'} {a₃' : y₃ ⟶ y₃'}
    (S₃ : a₃ ≫ b₃' ⟶ b₃ ≫ a₃') :
    pfSquare (assocTarget B (tensorFun B)) (a := a₁ ×ₘ (a₂ ×ₘ a₃)) (b := b₁ ×ₘ (b₂ ×ₘ b₃)) (b' := b₁' ×ₘ (b₂' ×ₘ b₃'))
        (a' := a₁' ×ₘ (a₂' ×ₘ a₃')) (S₁ ×ₘ (S₂ ×ₘ S₃)) =
      pfSquare (tensorFun B) (a := a₁ ×ₘ (a₂ ⊗ₘ a₃)) (b := b₁ ×ₘ (b₂ ⊗ₘ b₃)) (b' := b₁' ×ₘ (b₂' ⊗ₘ b₃'))
        (a' := a₁' ×ₘ (a₂' ⊗ₘ a₃'))
        (S₁ ×ₘ pfSquare (tensorFun B) (a := a₂ ×ₘ a₃) (b := b₂ ×ₘ b₃) (b' := b₂' ×ₘ b₃') (a' := a₂' ×ₘ a₃') (S₂ ×ₘ S₃)) := by
  rw [pfSquare_comp, pfSquare_prod, pfSquare_id]
  rfl

/-- A square of `B × B` under `⊗ ∘ swap`: the tensor square of the swapped pair. -/
theorem braidTarget_pfSquare {x₁ x₁' y₁ y₁' x₂ x₂' y₂ y₂' : B} {a₁ : x₁ ⟶ x₁'} {b₁ : x₁ ⟶ y₁} {b₁' : x₁' ⟶ y₁'}
    {a₁' : y₁ ⟶ y₁'} (S₁ : a₁ ≫ b₁' ⟶ b₁ ≫ a₁') {a₂ : x₂ ⟶ x₂'} {b₂ : x₂ ⟶ y₂} {b₂' : x₂' ⟶ y₂'} {a₂' : y₂ ⟶ y₂'}
    (S₂ : a₂ ≫ b₂' ⟶ b₂ ≫ a₂') :
    pfSquare (braidTarget B (tensorFun B)) (a := a₁ ×ₘ a₂) (b := b₁ ×ₘ b₂) (b' := b₁' ×ₘ b₂') (a' := a₁' ×ₘ a₂')
        (S₁ ×ₘ S₂) =
      pfSquare (tensorFun B) (a := a₂ ×ₘ a₁) (b := b₂ ×ₘ b₁) (b' := b₂' ×ₘ b₁') (a' := a₂' ×ₘ a₁') (S₂ ×ₘ S₁) := by
  rw [pfSquare_comp]
  have e : pfSquare (Bicategory.Prod.swap B B).toPseudofunctor (a := a₁ ×ₘ a₂) (b := b₁ ×ₘ b₂) (b' := b₁' ×ₘ b₂')
      (a' := a₁' ×ₘ a₂') (S₁ ×ₘ S₂) =
      (S₂ ×ₘ S₁ : (a₂ ×ₘ a₁) ≫ (b₂' ×ₘ b₁') ⟶ (b₂ ×ₘ b₁) ≫ (a₂' ×ₘ a₁')) := by
    change 𝟙 _ ≫ (S₂ ×ₘ S₁ : (a₂ ×ₘ a₁) ≫ (b₂' ×ₘ b₁') ⟶ (b₂ ×ₘ b₁) ≫ (a₂' ×ₘ a₁')) ≫ 𝟙 _ = _
    simp
  rw [e]
  rfl

end Endpoints

section Natural

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

/-- The naturality square of a genuine cell `c : E3Cell w₁ w₂` in the 1-cell `f` on the holes of its templates:
`(s.hom f) ◁ (c.fill X').eval ≫ transport f w₂ = transport f w₁ ≫ (c.fill X).eval ▷ (t.hom f)`. The statement of
`E3Cell.eval_natural`, as a predicate on `(c, f)` so that the one lemma per generator is stated in one line. -/
abbrev E3Cell.NatSquare {s t : Obj (Option B)} {w₁ w₂ : Word s t} (c : E3Cell w₁ w₂) {X X' : B} (f : X ⟶ X') : Prop :=
  s.hom f ◁ ((c.fill X').eval).hom ≫ (Word.transport f w₂).hom =
    (Word.transport f w₁).hom ≫ ((c.fill X).eval).hom ▷ t.hom f

variable {X X' : B} (f : X ⟶ X')

/-! ### The closure operations -/

theorem E3Cell.eval_natural_refl {s t : Obj (Option B)} (w : Word s t) : (E3Cell.refl w).NatSquare f := by
  simp [E3Cell.NatSquare, E3Cell.fill, E3Cell.eval]

theorem E3Cell.eval_natural_symm {s t : Obj (Option B)} {w₁ w₂ : Word s t} (c : E3Cell w₁ w₂) (ih : c.NatSquare f) :
    c.symm.NatSquare f :=
  sq_symm (c.fill X).eval (c.fill X').eval ih

theorem E3Cell.eval_natural_trans {s t : Obj (Option B)} {w₁ w₂ w₃ : Word s t} (c : E3Cell w₁ w₂) (c' : E3Cell w₂ w₃)
    (ih : c.NatSquare f) (ih' : c'.NatSquare f) : (c.trans c').NatSquare f :=
  sq_trans ih ih'

theorem E3Cell.eval_natural_compL {r s t : Obj (Option B)} (u : Word r s) {w₁ w₂ : Word s t} (c : E3Cell w₁ w₂)
    (ih : c.NatSquare f) : (E3Cell.compL u c).NatSquare f :=
  sqComp_natural_left (Word.transport f u).hom ih

theorem E3Cell.eval_natural_compR {s t r : Obj (Option B)} {w₁ w₂ : Word s t} (c : E3Cell w₁ w₂) (u : Word t r)
    (ih : c.NatSquare f) : (E3Cell.compR c u).NatSquare f :=
  sqComp_natural_right (Word.transport f u).hom ih

theorem E3Cell.eval_natural_whiskerL (p : Obj (Option B)) {s t : Obj (Option B)} {w₁ w₂ : Word s t} (c : E3Cell w₁ w₂)
    (ih : c.NatSquare f) : (E3Cell.whiskerL p c).NatSquare f := by
  simp only [E3Cell.NatSquare, E3Cell.fill, E3Cell.eval, Word.transport_hom_whiskerL, tlIso,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact pfSquare_natural₂ (tensorFun B) (by simp) ih

theorem E3Cell.eval_natural_whiskerR {s t : Obj (Option B)} {w₁ w₂ : Word s t} (c : E3Cell w₁ w₂) (q : Obj (Option B))
    (ih : c.NatSquare f) : (E3Cell.whiskerR c q).NatSquare f := by
  simp only [E3Cell.NatSquare, E3Cell.fill, E3Cell.eval, Word.transport_hom_whiskerR, trIso,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact pfSquare_natural₂ (tensorFun B) ih (by simp)

/-! ### The `⊙`-structure of `B` -/

theorem E3Cell.eval_natural_idComp {s t : Obj (Option B)} (w : Word s t) : (E3Cell.idComp w).NatSquare f :=
  sqComp_lunitor (Word.transport f w).hom

theorem E3Cell.eval_natural_compId {s t : Obj (Option B)} (w : Word s t) : (E3Cell.compId w).NatSquare f :=
  sqComp_runitor (Word.transport f w).hom

theorem E3Cell.eval_natural_compAssoc {s t r q : Obj (Option B)} (u : Word s t) (v : Word t r) (w : Word r q) :
    (E3Cell.compAssoc u v w).NatSquare f :=
  sqComp_assoc (Word.transport f u).hom (Word.transport f v).hom (Word.transport f w).hom

/-! ### The unit constraint and the tensorator of `⊗` -/

theorem E3Cell.eval_natural_whiskerLId (p s : Obj (Option B)) : (E3Cell.whiskerLId p s).NatSquare f :=
  pfSquare_unitor (tensorFun B) (a := p.hom f ×ₘ s.hom f)

theorem E3Cell.eval_natural_whiskerRId (s q : Obj (Option B)) : (E3Cell.whiskerRId s q).NatSquare f :=
  pfSquare_unitor (tensorFun B) (a := s.hom f ×ₘ q.hom f)

theorem E3Cell.eval_natural_whiskerLComp (p : Obj (Option B)) {s t r : Obj (Option B)} (u : Word s t) (v : Word t r) :
    (E3Cell.whiskerLComp p u v).NatSquare f :=
  pfSquare_tensoratorL (tensorFun B) (p.hom f) (Word.transport f u).hom (Word.transport f v).hom

theorem E3Cell.eval_natural_whiskerRComp {s t r : Obj (Option B)} (u : Word s t) (v : Word t r) (q : Obj (Option B)) :
    (E3Cell.whiskerRComp u v q).NatSquare f :=
  pfSquare_tensoratorR (tensorFun B) (Word.transport f u).hom (Word.transport f v).hom (q.hom f)

/-! ### The interchanger -/

theorem E3Cell.eval_natural_interchange {s s' t t' : Obj (Option B)} (u : Word s s') (v : Word t t')
    (h : u.braids = [] ∨ v.braids = []) : (E3Cell.interchange u v h).NatSquare f :=
  pfSquare_interchange (tensorFun B) (Word.transport f u).hom (Word.transport f v).hom

/-! ### The associator: unit, counit, pentagonator -/

theorem E3Cell.eval_natural_assocUnit (s t r : Obj (Option B)) : (E3Cell.assocUnit s t r).NatSquare f :=
  (assocEquiv B).unit.hom.as.naturality (s.hom f ×ₘ (t.hom f ×ₘ r.hom f))

theorem E3Cell.eval_natural_assocCounit (s t r : Obj (Option B)) : (E3Cell.assocCounit s t r).NatSquare f :=
  (assocEquiv B).counit.hom.as.naturality (s.hom f ×ₘ (t.hom f ×ₘ r.hom f))

theorem E3Cell.eval_natural_pentagon (s t r q : Obj (Option B)) : (E3Cell.pentagon s t r q).NatSquare f :=
  MonoidalBicategoryWeak.pentagonator_naturality (s.hom f) (t.hom f) (r.hom f) (q.hom f)

/-! ### The pseudonaturality 2-cells of `a`, `a•` and `b` at one-argument words -/

theorem E3Cell.eval_natural_assocNatM (s : Obj (Option B)) {t t' : Obj (Option B)} (v : Word t t') (r : Obj (Option B)) :
    (E3Cell.assocNatM s v r).NatSquare f := by
  have k := transSquare (assocEquiv B).hom (a := s.hom f ×ₘ (t.hom f ×ₘ r.hom f))
    (b := 𝟙 (s.fill X).eval ×ₘ ((v.fill X).eval ×ₘ 𝟙 (r.fill X).eval))
    (b' := 𝟙 (s.fill X').eval ×ₘ ((v.fill X').eval ×ₘ 𝟙 (r.fill X').eval)) (a' := s.hom f ×ₘ (t'.hom f ×ₘ r.hom f))
    (((ρ_ (s.hom f)).hom ≫ (λ_ (s.hom f)).inv) ×ₘ ((Word.transport f v).hom ×ₘ ((ρ_ (r.hom f)).hom ≫ (λ_ (r.hom f)).inv)))
  rw [assocSource_pfSquare, assocTarget_pfSquare] at k
  exact k

theorem E3Cell.eval_natural_assocInvNatM (s : Obj (Option B)) {t t' : Obj (Option B)} (v : Word t t')
    (r : Obj (Option B)) : (E3Cell.assocInvNatM s v r).NatSquare f := by
  have k := transSquare (assocEquiv B).inv (a := s.hom f ×ₘ (t.hom f ×ₘ r.hom f))
    (b := 𝟙 (s.fill X).eval ×ₘ ((v.fill X).eval ×ₘ 𝟙 (r.fill X).eval))
    (b' := 𝟙 (s.fill X').eval ×ₘ ((v.fill X').eval ×ₘ 𝟙 (r.fill X').eval)) (a' := s.hom f ×ₘ (t'.hom f ×ₘ r.hom f))
    (((ρ_ (s.hom f)).hom ≫ (λ_ (s.hom f)).inv) ×ₘ ((Word.transport f v).hom ×ₘ ((ρ_ (r.hom f)).hom ≫ (λ_ (r.hom f)).inv)))
  rw [assocSource_pfSquare, assocTarget_pfSquare] at k
  exact k

theorem E3Cell.eval_natural_braidNatL {s s' : Obj (Option B)} (u : Word s s') (hu : u.braids = []) (t : Obj (Option B)) :
    (E3Cell.braidNatL u hu t).NatSquare f := by
  have k := transSquare (braidEquiv B).hom (a := s.hom f ×ₘ t.hom f) (b := (u.fill X).eval ×ₘ 𝟙 (t.fill X).eval)
    (b' := (u.fill X').eval ×ₘ 𝟙 (t.fill X').eval) (a' := s'.hom f ×ₘ t.hom f)
    ((Word.transport f u).hom ×ₘ ((ρ_ (t.hom f)).hom ≫ (λ_ (t.hom f)).inv))
  rw [braidTarget_pfSquare] at k
  exact k

theorem E3Cell.eval_natural_braidNatR (s : Obj (Option B)) {t t' : Obj (Option B)} (v : Word t t') (hv : v.braids = []) :
    (E3Cell.braidNatR s v hv).NatSquare f := by
  have k := transSquare (braidEquiv B).hom (a := s.hom f ×ₘ t.hom f) (b := 𝟙 (s.fill X).eval ×ₘ (v.fill X).eval)
    (b' := 𝟙 (s.fill X').eval ×ₘ (v.fill X').eval) (a' := s.hom f ×ₘ t'.hom f)
    (((ρ_ (s.hom f)).hom ≫ (λ_ (s.hom f)).inv) ×ₘ (Word.transport f v).hom)
  rw [braidTarget_pfSquare] at k
  exact k

theorem E3Cell.eval_natural_assocNatL {s s' : Obj (Option B)} (u : Word s s') (t r : Obj (Option B)) :
    (E3Cell.assocNatL u t r).NatSquare f := by
  have k := transSquare (assocEquiv B).hom (a := s.hom f ×ₘ (t.hom f ×ₘ r.hom f))
    (b := (u.fill X).eval ×ₘ (𝟙 (t.fill X).eval ×ₘ 𝟙 (r.fill X).eval))
    (b' := (u.fill X').eval ×ₘ (𝟙 (t.fill X').eval ×ₘ 𝟙 (r.fill X').eval)) (a' := s'.hom f ×ₘ (t.hom f ×ₘ r.hom f))
    ((Word.transport f u).hom ×ₘ (((ρ_ (t.hom f)).hom ≫ (λ_ (t.hom f)).inv) ×ₘ ((ρ_ (r.hom f)).hom ≫ (λ_ (r.hom f)).inv)))
  rw [assocSource_pfSquare, assocTarget_pfSquare] at k
  have hX := pfSquare_natural₂ (tensorFun B) (k := t.hom f ⊗ₘ r.hom f) (k' := t.hom f ⊗ₘ r.hom f)
    (show s.hom f ◁ 𝟙 (u.fill X').eval ≫ (Word.transport f u).hom =
        (Word.transport f u).hom ≫ 𝟙 (u.fill X).eval ▷ s'.hom f by simp)
    (pfSquare_unitor (tensorFun B) (a := t.hom f ×ₘ r.hom f))
  exact sq_paste_left k hX

theorem E3Cell.eval_natural_assocNatR (s t : Obj (Option B)) {r r' : Obj (Option B)} (w : Word r r') :
    (E3Cell.assocNatR s t w).NatSquare f := by
  have k := transSquare (assocEquiv B).hom (a := s.hom f ×ₘ (t.hom f ×ₘ r.hom f))
    (b := 𝟙 (s.fill X).eval ×ₘ (𝟙 (t.fill X).eval ×ₘ (w.fill X).eval))
    (b' := 𝟙 (s.fill X').eval ×ₘ (𝟙 (t.fill X').eval ×ₘ (w.fill X').eval)) (a' := s.hom f ×ₘ (t.hom f ×ₘ r'.hom f))
    (((ρ_ (s.hom f)).hom ≫ (λ_ (s.hom f)).inv) ×ₘ (((ρ_ (t.hom f)).hom ≫ (λ_ (t.hom f)).inv) ×ₘ (Word.transport f w).hom))
  rw [assocSource_pfSquare, assocTarget_pfSquare] at k
  have hX := pfSquare_natural₂ (tensorFun B) (a := s.hom f ⊗ₘ t.hom f) (a' := s.hom f ⊗ₘ t.hom f)
    (pfSquare_unitor_inv (tensorFun B) (a := s.hom f ×ₘ t.hom f))
    (show r.hom f ◁ 𝟙 (w.fill X').eval ≫ (Word.transport f w).hom =
        (Word.transport f w).hom ≫ 𝟙 (w.fill X).eval ▷ r'.hom f by simp)
  exact sq_paste_right k hX

theorem E3Cell.eval_natural_assocInvNatL {s s' : Obj (Option B)} (u : Word s s') (t r : Obj (Option B)) :
    (E3Cell.assocInvNatL u t r).NatSquare f := by
  have k := transSquare (assocEquiv B).inv (a := s.hom f ×ₘ (t.hom f ×ₘ r.hom f))
    (b := (u.fill X).eval ×ₘ (𝟙 (t.fill X).eval ×ₘ 𝟙 (r.fill X).eval))
    (b' := (u.fill X').eval ×ₘ (𝟙 (t.fill X').eval ×ₘ 𝟙 (r.fill X').eval)) (a' := s'.hom f ×ₘ (t.hom f ×ₘ r.hom f))
    ((Word.transport f u).hom ×ₘ (((ρ_ (t.hom f)).hom ≫ (λ_ (t.hom f)).inv) ×ₘ ((ρ_ (r.hom f)).hom ≫ (λ_ (r.hom f)).inv)))
  rw [assocSource_pfSquare, assocTarget_pfSquare] at k
  have hX := pfSquare_natural₂ (tensorFun B) (k := t.hom f ⊗ₘ r.hom f) (k' := t.hom f ⊗ₘ r.hom f)
    (show s.hom f ◁ 𝟙 (u.fill X').eval ≫ (Word.transport f u).hom =
        (Word.transport f u).hom ≫ 𝟙 (u.fill X).eval ▷ s'.hom f by simp)
    (pfSquare_unitor_inv (tensorFun B) (a := t.hom f ×ₘ r.hom f))
  exact sq_paste_right k hX

theorem E3Cell.eval_natural_assocInvNatR (s t : Obj (Option B)) {r r' : Obj (Option B)} (w : Word r r') :
    (E3Cell.assocInvNatR s t w).NatSquare f := by
  have k := transSquare (assocEquiv B).inv (a := s.hom f ×ₘ (t.hom f ×ₘ r.hom f))
    (b := 𝟙 (s.fill X).eval ×ₘ (𝟙 (t.fill X).eval ×ₘ (w.fill X).eval))
    (b' := 𝟙 (s.fill X').eval ×ₘ (𝟙 (t.fill X').eval ×ₘ (w.fill X').eval)) (a' := s.hom f ×ₘ (t.hom f ×ₘ r'.hom f))
    (((ρ_ (s.hom f)).hom ≫ (λ_ (s.hom f)).inv) ×ₘ (((ρ_ (t.hom f)).hom ≫ (λ_ (t.hom f)).inv) ×ₘ (Word.transport f w).hom))
  rw [assocSource_pfSquare, assocTarget_pfSquare] at k
  have hX := pfSquare_natural₂ (tensorFun B) (a := s.hom f ⊗ₘ t.hom f) (a' := s.hom f ⊗ₘ t.hom f)
    (pfSquare_unitor (tensorFun B) (a := s.hom f ×ₘ t.hom f))
    (show r.hom f ◁ 𝟙 (w.fill X').eval ≫ (Word.transport f w).hom =
        (Word.transport f w).hom ≫ 𝟙 (w.fill X).eval ▷ r'.hom f by simp)
  exact sq_paste_left k hX

/-! ### The theorem -/

/-- **Every genuine (E3) cell is natural in the 1-cell on a strand** (DAG node `lem_e3_bookkeeping_cell_natural`): for
templates `w₁ w₂ : Word s t` over `Option B`, a genuine cell `c : E3Cell w₁ w₂` and a 1-cell `f : X ⟶ X'`, the square
`(s.hom f) ◁ (c.fill X').eval ≫ transport f w₂ = transport f w₁ ≫ (c.fill X).eval ▷ (t.hom f)` commutes. Structural
recursion on `c`: one lemma per generator (the module's `E3Cell.eval_natural_<generator>`), the closure operations by the
induction hypothesis. -/
theorem E3Cell.eval_natural : ∀ {s t : Obj (Option B)} {w₁ w₂ : Word s t} (c : E3Cell w₁ w₂),
    s.hom f ◁ ((c.fill X').eval).hom ≫ (Word.transport f w₂).hom =
      (Word.transport f w₁).hom ≫ ((c.fill X).eval).hom ▷ t.hom f
  | _, _, _, _, .refl w => E3Cell.eval_natural_refl f w
  | _, _, _, _, .symm c => E3Cell.eval_natural_symm f c (E3Cell.eval_natural c)
  | _, _, _, _, .trans c c' => E3Cell.eval_natural_trans f c c' (E3Cell.eval_natural c) (E3Cell.eval_natural c')
  | _, _, _, _, .compL u c => E3Cell.eval_natural_compL f u c (E3Cell.eval_natural c)
  | _, _, _, _, .compR c u => E3Cell.eval_natural_compR f c u (E3Cell.eval_natural c)
  | _, _, _, _, .whiskerL p c => E3Cell.eval_natural_whiskerL f p c (E3Cell.eval_natural c)
  | _, _, _, _, .whiskerR c q => E3Cell.eval_natural_whiskerR f c q (E3Cell.eval_natural c)
  | _, _, _, _, .idComp w => E3Cell.eval_natural_idComp f w
  | _, _, _, _, .compId w => E3Cell.eval_natural_compId f w
  | _, _, _, _, .compAssoc u v w => E3Cell.eval_natural_compAssoc f u v w
  | _, _, _, _, .whiskerLId p s => E3Cell.eval_natural_whiskerLId f p s
  | _, _, _, _, .whiskerRId s q => E3Cell.eval_natural_whiskerRId f s q
  | _, _, _, _, .whiskerLComp p u v => E3Cell.eval_natural_whiskerLComp f p u v
  | _, _, _, _, .whiskerRComp u v q => E3Cell.eval_natural_whiskerRComp f u v q
  | _, _, _, _, .interchange u v h => E3Cell.eval_natural_interchange f u v h
  | _, _, _, _, .assocUnit s t r => E3Cell.eval_natural_assocUnit f s t r
  | _, _, _, _, .assocCounit s t r => E3Cell.eval_natural_assocCounit f s t r
  | _, _, _, _, .pentagon s t r q => E3Cell.eval_natural_pentagon f s t r q
  | _, _, _, _, .assocNatL u t r => E3Cell.eval_natural_assocNatL f u t r
  | _, _, _, _, .assocNatM s v r => E3Cell.eval_natural_assocNatM f s v r
  | _, _, _, _, .assocNatR s t w => E3Cell.eval_natural_assocNatR f s t w
  | _, _, _, _, .assocInvNatL u t r => E3Cell.eval_natural_assocInvNatL f u t r
  | _, _, _, _, .assocInvNatM s v r => E3Cell.eval_natural_assocInvNatM f s v r
  | _, _, _, _, .assocInvNatR s t w => E3Cell.eval_natural_assocInvNatR f s t w
  | _, _, _, _, .braidNatL u hu t => E3Cell.eval_natural_braidNatL f u hu t
  | _, _, _, _, .braidNatR s v hv => E3Cell.eval_natural_braidNatR f s v hv

end Natural

end Cattrace.BraidedMonoidalBicategory
