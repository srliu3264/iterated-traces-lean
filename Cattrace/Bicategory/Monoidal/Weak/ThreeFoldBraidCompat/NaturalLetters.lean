import Cattrace.Bicategory.Monoidal.Weak.E3CellsNatural
import Cattrace.Bicategory.Monoidal.Weak.Sylleptic
import Cattrace.Bicategory.Monoidal.BraidingNaturalityTensorFactor
import Cattrace.Bicategory.ComponentModification

/-!
# The per-letter naturality squares of `Ξ_weak`, `Ξ'_weak` (the bricks of the node's part (iii))

DAG node `lem_3_fold_braid_compat_weak` (iii), G4 hand P5 (2026-11-14). The chains `tenStrandBraidCompat<P>_weak`,
`sixStrandBraidCompatInv_weak` (`Weak.ThreeFoldBraidCompat.TenStrand*`, `SixStrand`) are composites `L₁ ≪≫ L₂ ≪≫ …` of letters,
each letter an atomic cell — a genuine (E3) cell `E3Cell.eval (e3…)`, a hexagon modification `hexRVar₁`/`hexSVar₁`, the
syllepsis `ν`, the pseudonaturality `braidNat` of `b` at a braiding, the interchanger `blockInterchange`, an associator or unitor
of `B` — whiskered into the word by `whiskerLeftIso`/`whiskerRightIso` (the `⊙`-factors beside it) and `tlIso`/`trIso` (the
tensor factors beside it). The naturality of a chain in the 1-cell `f : X ⟶ X'` carried by one strand (the hole of a template
over `Option B`, `ThreeFoldBraidCompat.Syntax`) is the pasting of one square per letter, in the chain's order, each square
being the modification axiom `IsModif (Word.transport f w₁) (Word.transport f w₂) (L X').hom (L X).hom` of
`Cattrace.Bicategory.ComponentModification` (`x ◁ θ ≫ n'.hom = n.hom ≫ θ' ▷ y`) between the pseudonaturality squares
`Word.transport f w` of the letter's source and target templates. This module states the square of every ATOMIC letter once,
generically in the templates, and the two whiskerings `tlIso`/`trIso` as closure rules; the `≪≫`-pasting, the `⊙`-whiskerings
and the associators/unitors of `B` are `IsModif.trans`, `IsModif.whiskerLeft/whiskerRight`, `IsModif.associator(_inv)`,
`IsModif.leftUnitor(_inv)`, `IsModif.rightUnitor(_inv)`, `IsModif.symm` of `ComponentModification` — which apply directly
because `Word.transport f (Word.comp g h) = compNat (Word.transport f g) (Word.transport f h)`,
`Word.transport f (Word.id s) = idNat (s.hom f)`, `Word.transport f (Word.whiskerL p g) = whiskerNatLeft (p.hom f) (…)`,
`Word.transport f (Word.braid s t) = braidNat (s.hom f) (t.hom f)` hold by `rfl` (Syntax.lean l. 136-160; P4's
`Word.transport_hom_*`). The generated modules `Natural*` of the set instantiate these bricks letter by letter.

* `transportModif_e3`: a genuine (E3) cell, `lem_e3_bookkeeping_cell_natural` (`E3Cell.eval_natural`) read as an `IsModif`.
* `transportModif_tlIso`, `transportModif_trIso`: the tensor whiskerings `𝟙 W ⊗ e`, `e ⊗ 𝟙 W` of a cell that commutes with two
  squares commute with their `whiskerNatLeft g`/`whiskerNatRight _ g` (the `whiskerL`/`whiskerR` clauses of `Word.transport`; the
  pseudofunctor `⊗` on squares, `pfSquare_natural₂`), stated in the `IsModif` calculus like `IsModif.whiskerLeft/whiskerRight`
  (`whiskerNatLeft_hom_pfSquare`, `whiskerNatRight_hom_pfSquare`: their `hom`s are P4's `pfSquare`, by `rfl`).
* `transportModif_hexSVar₁`, `transportModif_hexRVar₁`: the hexagon variations `S_1`, `R_1` (`hexagonS`/`hexagonR` conjugated by the
  unit/counit of `a` through `varSrcFirst`/`varSrcLast`), by the modification axioms `hexSVar₁_isModif`, `hexRVar₁_isModif` of
  `lem_braiding_naturality_tensor_factor` (Weak hex struct), whose squares ARE the transports of the hexagon's two words.
* `transportModif_syllepsis`: the syllepsis `ν`, by the field `syllepsis_naturality` of `def_sylleptic_monoidal_bicategory_weak`
  (the transport of `b ⊙ b` is `syllepsisSrcNat`, of the identity word the unitor pair).
* `transportModif_braidNatL`, `transportModif_braidNatR`: the pseudonaturality 2-cell `b_{(u, U)}`, `b_{(U, v)}` of the braiding at ANY
  word (a braiding included; P4's `eval_natural_braidNatL/R` without the braiding-free side condition, which only the E3 syntax needs):
  the square brick `transSquare` of the strong transformation `b` at the transport of `(u, U)`/`(U, v)` in `B × B`.
* `transportModif_interchange`: the interchanger of two blocks at ANY words (both may carry braidings; P4's
  `eval_natural_interchange` without the side condition): `pfSquare_interchange` of `⊗`.

Every statement binds only the structure its letter needs (`BraidedMonoidalBicategoryStructWeak`, the hex struct for the hexagons,
the sylleptic struct for `ν`); nothing is assumed beyond the pseudonaturality and modification axioms of the weak data.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory Cattrace.E3Natural

section Letters

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B] {X X' : B} (f : X ⟶ X')

/-- A genuine (E3) cell between two templates commutes with the transports of its templates
(`lem_e3_bookkeeping_cell_natural`), as an `IsModif`. -/
theorem transportModif_e3 {s t : Obj (Option B)} {w₁ w₂ : Word s t} (c : E3Cell w₁ w₂) :
    IsModif (Word.transport f w₁) (Word.transport f w₂) ((c.fill X').eval).hom ((c.fill X).eval).hom :=
  E3Cell.eval_natural f c

/-- The `hom` of `whiskerNatLeft g n` is the image of the square `(ρ_ g ≫ λ_ g⁻¹) ×ₘ n.hom` under `⊗` (`pfSquare`, P4's calculus);
by `rfl`. -/
theorem whiskerNatLeft_hom_pfSquare {A A' : B} (g : A ⟶ A') {P Q R S : B} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R}
    (n : x ≫ s ≅ t ≫ y) :
    (whiskerNatLeft g n).hom =
      pfSquare (tensorFun B) (a := g ×ₘ x) (b := 𝟙 A ×ₘ t) (b' := 𝟙 A' ×ₘ s) (a' := g ×ₘ y) (((ρ_ g).hom ≫ (λ_ g).inv) ×ₘ n.hom) := rfl

/-- The `hom` of `whiskerNatRight n g` is the image of the square `n.hom ×ₘ (ρ_ g ≫ λ_ g⁻¹)` under `⊗`; by `rfl`. -/
theorem whiskerNatRight_hom_pfSquare {P Q R S : B} {x : P ⟶ Q} {s : Q ⟶ R} {t : P ⟶ S} {y : S ⟶ R} (n : x ≫ s ≅ t ≫ y)
    {A A' : B} (g : A ⟶ A') :
    (whiskerNatRight n g).hom =
      pfSquare (tensorFun B) (a := x ×ₘ g) (b := t ×ₘ 𝟙 A) (b' := s ×ₘ 𝟙 A') (a' := y ×ₘ g) (n.hom ×ₘ ((ρ_ g).hom ≫ (λ_ g).inv)) := rfl

/-- The tensor whiskering `𝟙 W ⊗ e` (`tlIso`) of a cell that commutes with two squares commutes with their `whiskerNatLeft g`
(the `whiskerL` clause of `Word.transport`): the pseudofunctor `⊗` on squares, `pfSquare_natural₂`. Stated in the `IsModif`
calculus, as `IsModif.whiskerLeft` is, so that it applies to squares in canonical expanded form. -/
theorem transportModif_tlIso {A A' : B} (g : A ⟶ A') {P Q R S : B} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {e : t ≅ t'} {e' : s ≅ s'} (h : IsModif n n' e'.hom e.hom) :
    IsModif (whiskerNatLeft g n) (whiskerNatLeft g n') (tlIso A' e').hom (tlIso A e).hom := by
  unfold IsModif at h ⊢
  simp only [whiskerNatLeft_hom_pfSquare, tlIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact pfSquare_natural₂ (tensorFun B) (by simp) h

/-- The tensor whiskering `e ⊗ 𝟙 W` (`trIso`) of a cell that commutes with two squares commutes with their `whiskerNatRight _ g`
(the `whiskerR` clause of `Word.transport`). -/
theorem transportModif_trIso {A A' : B} (g : A ⟶ A') {P Q R S : B} {x : P ⟶ Q} {s s' : Q ⟶ R} {t t' : P ⟶ S} {y : S ⟶ R}
    {n : x ≫ s ≅ t ≫ y} {n' : x ≫ s' ≅ t' ≫ y} {e : t ≅ t'} {e' : s ≅ s'} (h : IsModif n n' e'.hom e.hom) :
    IsModif (whiskerNatRight n g) (whiskerNatRight n' g) (trIso e' A').hom (trIso e A).hom := by
  unfold IsModif at h ⊢
  simp only [whiskerNatRight_hom_pfSquare, trIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  exact pfSquare_natural₂ (tensorFun B) h (by simp)

/-- The pseudonaturality 2-cell `b_{(U_s, v)}` of the braiding at any word `v` (a braiding included) commutes with the transports
of `(U_s ⊗ v) ⊙ b` and `b ⊙ (v ⊗ U_s)`: the square brick `transSquare` of `b` at the transport of `(U_s, v)`. -/
theorem transportModif_braidNatR (s : Obj (Option B)) {t t' : Obj (Option B)} (v : Word t t') :
    IsModif (Word.transport f (Word.comp (Word.whiskerL s v) (Word.braid s t')))
      (Word.transport f (Word.comp (Word.braid s t) (Word.whiskerR v s)))
      (braidNat (𝟙 (s.fill X').eval) (v.fill X').eval).hom (braidNat (𝟙 (s.fill X).eval) (v.fill X).eval).hom := by
  unfold IsModif
  have k := transSquare (braidEquiv B).hom (a := s.hom f ×ₘ t.hom f) (b := 𝟙 (s.fill X).eval ×ₘ (v.fill X).eval)
    (b' := 𝟙 (s.fill X').eval ×ₘ (v.fill X').eval) (a' := s.hom f ×ₘ t'.hom f)
    (((ρ_ (s.hom f)).hom ≫ (λ_ (s.hom f)).inv) ×ₘ (Word.transport f v).hom)
  rw [braidTarget_pfSquare] at k
  exact k

/-- The pseudonaturality 2-cell `b_{(u, U_t)}` of the braiding at any word `u` commutes with the transports of `(u ⊗ U_t) ⊙ b` and
`b ⊙ (U_t ⊗ u)`. -/
theorem transportModif_braidNatL {s s' : Obj (Option B)} (u : Word s s') (t : Obj (Option B)) :
    IsModif (Word.transport f (Word.comp (Word.whiskerR u t) (Word.braid s' t)))
      (Word.transport f (Word.comp (Word.braid s t) (Word.whiskerL t u)))
      (braidNat (u.fill X').eval (𝟙 (t.fill X').eval)).hom (braidNat (u.fill X).eval (𝟙 (t.fill X).eval)).hom := by
  unfold IsModif
  have k := transSquare (braidEquiv B).hom (a := s.hom f ×ₘ t.hom f) (b := (u.fill X).eval ×ₘ 𝟙 (t.fill X).eval)
    (b' := (u.fill X').eval ×ₘ 𝟙 (t.fill X').eval) (a' := s'.hom f ×ₘ t.hom f)
    ((Word.transport f u).hom ×ₘ ((ρ_ (t.hom f)).hom ≫ (λ_ (t.hom f)).inv))
  rw [braidTarget_pfSquare] at k
  exact k

/-- The interchanger of two blocks at any words `u`, `v` (both may carry braidings), in the direction
`(u ⊗ U_t) ⊙ (U_{s'} ⊗ v) ⇒ (U_s ⊗ v) ⊙ (u ⊗ U_{t'})` (`(blockInterchange u v).symm`), commutes with the transports:
the pseudofunctor pasting law of `⊗` with the unitor pairs (`pfSquare_interchange`). -/
theorem transportModif_interchange {s s' t t' : Obj (Option B)} (u : Word s s') (v : Word t t') :
    IsModif (Word.transport f (Word.comp (Word.whiskerR u t) (Word.whiskerL s' v)))
      (Word.transport f (Word.comp (Word.whiskerL s v) (Word.whiskerR u t')))
      ((blockInterchange (u.fill X').eval (v.fill X').eval).symm).hom
      ((blockInterchange (u.fill X).eval (v.fill X).eval).symm).hom :=
  pfSquare_interchange (tensorFun B) (Word.transport f u).hom (Word.transport f v).hom

end Letters

section Hexagons

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B] {X X' : B} (f : X ⟶ X')

/-- The hexagon variation `S_1 = hexSVar₁ : b_{(s⊗t), r} ≅ a ⊙ (U_s ⊗ b_{t,r}) ⊙ a• ⊙ (b_{s,r} ⊗ U_t) ⊙ a` commutes with the
transports of its two words: the modification axiom `hexSVar₁_isModif`, whose two squares are these transports. -/
theorem transportModif_hexSVar₁ (s t r : Obj (Option B)) :
    IsModif (Word.transport f (Word.braid (s.tensor t) r))
      (Word.transport f (Word.comp (Word.assoc s t r) (Word.comp (Word.whiskerL s (Word.braid t r))
        (Word.comp (Word.assocInv s r t) (Word.comp (Word.whiskerR (Word.braid s r) t) (Word.assoc r s t))))))
      (hexSVar₁ (s.fill X').eval (t.fill X').eval (r.fill X').eval).hom
      (hexSVar₁ (s.fill X).eval (t.fill X).eval (r.fill X).eval).hom :=
  hexSVar₁_isModif (s.hom f) (t.hom f) (r.hom f)

/-- The hexagon variation `R_1 = hexRVar₁ : b_{s, (t⊗r)} ≅ a• ⊙ (b_{s,t} ⊗ U_r) ⊙ a ⊙ (U_t ⊗ b_{s,r}) ⊙ a•` commutes with the
transports of its two words: the modification axiom `hexRVar₁_isModif`. -/
theorem transportModif_hexRVar₁ (s t r : Obj (Option B)) :
    IsModif (Word.transport f (Word.braid s (t.tensor r)))
      (Word.transport f (Word.comp (Word.assocInv s t r) (Word.comp (Word.whiskerR (Word.braid s t) r)
        (Word.comp (Word.assoc t s r) (Word.comp (Word.whiskerL t (Word.braid s r)) (Word.assocInv t r s))))))
      (hexRVar₁ (s.fill X').eval (t.fill X').eval (r.fill X').eval).hom
      (hexRVar₁ (s.fill X).eval (t.fill X).eval (r.fill X).eval).hom :=
  hexRVar₁_isModif (s.hom f) (t.hom f) (r.hom f)

end Hexagons

section Syllepsis

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B] {X X' : B} (f : X ⟶ X')

/-- The syllepsis `ν_{s,t} : b_{s,t} ⊙ b_{t,s} ≅ U` commutes with the transports of `b ⊙ b` (`syllepsisSrcNat`) and of the identity
word (the unitor pair): the field `syllepsis_naturality`. -/
theorem transportModif_syllepsis (s t : Obj (Option B)) :
    IsModif (Word.transport f (Word.comp (Word.braid s t) (Word.braid t s))) (Word.transport f (Word.id (s.tensor t)))
      (SyllepticMonoidalBicategory.syllepsis (s.fill X').eval (t.fill X').eval).hom
      (SyllepticMonoidalBicategory.syllepsis (s.fill X).eval (t.fill X).eval).hom :=
  SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality (s.hom f) (t.hom f)

end Syllepsis

end Cattrace.BraidedMonoidalBicategory
