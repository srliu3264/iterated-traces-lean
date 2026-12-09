import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.BraidsShape

/-!
# The genuine (E3) bookkeeping cells `E3Cell`, part 1: the syntax and `fill`

DAG node `def_e3_bookkeeping_cell` (G4, 2026-11-14): the weak replacement of the quasistrict bookkeeping cells `Cell` of
`Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Cells` (node `lem_3_fold_braid_compat_assoc_bookkeeping`). The quasistrict
`Cell` has 29 generators; its 29th, `ofBraidsEq`, evaluates to the cast `eqToIso (Word.eval_eq_of_braids_eq _ _ h)`, which is
true only in a quasistrict `B`, and `rebr w₁ w₂` is that cast under another name (the hidden cast found by G1 hand S16,
`coord/changes/later_inplace_set.md` §1; `coord/changes/rebr_refounding.md`). `E3Cell` is the quasistrict `Cell` without that
generator: the 28 GENUINE (E3) bookkeeping cells, the ones that are structure cells of a fully weak braided monoidal bicategory
(Campbell–Ponto Definitions 6.3 and 6.10, `literature/iterated_traces-src/iterated_traces.tex` lines 963, 1052, after Stay,
`literature/stay-compact-closed-bicategories/src/ccb.tex`: the monoidal data and axioms lines 690-1103, the pentagonator
703-720, the braiding as a pseudonatural adjoint equivalence 1119-1121). They make explicit the (E3) bookkeeping that Figures
7.1/7.2 of the paper suppress (the associativity and unit 1-cells of `⊗` and the tensorator, line 1270; "the small regions
commute by naturality", line 1272): `lem_3_fold_braid_compat` step 11 (a).

This module is PURE SYNTAX, generic in the strand type `B` like `Obj`, `Word`, `Word.braids` and `Word.fill` of
`ThreeFoldBraidCompat.Syntax` (no class is bound: `E3Cell`, `E3Cell.fill` and the lemma `Word.braids_fill_of_eq_nil` mention
only words and their positioned braidings). The evaluation `E3Cell.eval` over `Cattrace.BraidedMonoidalBicategoryStructWeak`
is `Cattrace.Bicategory.Monoidal.Weak.E3CellsEval`; the inclusion into the quasistrict `Cell` with its evaluation compatibility
is `Cattrace.Bicategory.Monoidal.Weak.E3CellsToCell` (the node's `lean.parts`).

Conventions: `Word s t` are the coherence words of `ThreeFoldBraidCompat.Syntax` (composites of `a`, `a•`, `b`, identities,
whiskered by identity 1-cells of tensor words), `Word.braids` their positioned braidings; 1-cells compose in diagrammatic
order (`u.comp v` = "`u` then `v`"). Every generator relates two words with the SAME positioned braidings; the hexagon
modifications `R`, `S`, the syllepsis `ν`, the pseudonaturality of `b` at a braiding and the interchange of two braidings
change the positioned braidings and are NOT (E3) cells: the chains apply them explicitly.
-/

universe u

namespace Cattrace.BraidedMonoidalBicategory

section E3Cells

variable {B : Type u}

/-- **The genuine (E3) bookkeeping 2-cells** between two coherence words (DAG node `def_e3_bookkeeping_cell`): the 28
generators of the quasistrict `Cell` (`ThreeFoldBraidCompat/Cells.lean`, the (E3) cells of
`lem_3_fold_braid_compat_assoc_bookkeeping`) WITHOUT its 29th generator `ofBraidsEq`, which is a cast. An `E3Cell w₁ w₂` is a
composite (`refl`, `symm`, `trans`), whiskered by words (`compL`, `compR`) and by tensor words (`whiskerL`, `whiskerR`), of
the generators: the unitors and associator of `B` for `⊙` (`idComp`, `compId`, `compAssoc`); the unit constraint `ι` of `⊗`
at identities (`whiskerLId`, `whiskerRId`: `U_p ⊗ U_s ⇒ U_{p⊗s}`); the tensorator `χ` at pairs with an identity
(`whiskerLComp`, `whiskerRComp`: `(U_p ⊗ u) ⊙ (U_p ⊗ v) ⇒ U_p ⊗ (u ⊙ v)` and its mirror); the interchanger of a block with a
braiding-free block (`interchange`, with the side condition `u.braids = [] ∨ v.braids = []`); the unit and counit of the
adjoint equivalence `a ⊣ a•` (`assocUnit`, `assocCounit`); the pentagonator `π` (`pentagon`); the pseudonaturality 2-cells
of `a` and `a•` in each of their three arguments at a one-argument word (`assocNatL/M/R`, `assocInvNatL/M/R`); and the
pseudonaturality 2-cells of `b` at braiding-free words (`braidNatL`, `braidNatR`, with the side condition that the word
has no braiding). Every generator relates two words with the same positioned braidings (`Word.braids`), so a cell between
two words certifies that they differ by bookkeeping only; in a fully weak `B` each generator is a GENUINE structure cell
(`E3Cell.eval`, module `Weak.E3CellsEval`), where the quasistrict chain used the cast `rebr`. In a quasistrict `B` the
inclusion `E3Cell.toCell` reads a genuine cell as the old one (`Weak.E3CellsToCell`).

The constructors are those of `Cell` with their names, binders and types unchanged (Cells.lean lines 33-68), so that the
generators' emitter (`dag/generators/three_fold_braid_compat`, node `lem_3_fold_braid_compat_weak`) writes an `E3Cell` term
as it would a `Cell` term and `E3Cell.toCell` is constructor by constructor. The type binds no class. -/
inductive E3Cell : ∀ {s t : Obj B}, Word s t → Word s t → Type u
  /-- The identity cell of a word. -/
  | refl {s t : Obj B} (w : Word s t) : E3Cell w w
  /-- The inverse of a cell. -/
  | symm {s t : Obj B} {w₁ w₂ : Word s t} : E3Cell w₁ w₂ → E3Cell w₂ w₁
  /-- The vertical composite of two cells. -/
  | trans {s t : Obj B} {w₁ w₂ w₃ : Word s t} : E3Cell w₁ w₂ → E3Cell w₂ w₃ → E3Cell w₁ w₃
  /-- Whiskering by a word on the left of `⊙`: `u ◁ c`. -/
  | compL {r s t : Obj B} (u : Word r s) {w₁ w₂ : Word s t} : E3Cell w₁ w₂ → E3Cell (u.comp w₁) (u.comp w₂)
  /-- Whiskering by a word on the right of `⊙`: `c ▷ u`. -/
  | compR {s t r : Obj B} {w₁ w₂ : Word s t} : E3Cell w₁ w₂ → (u : Word t r) → E3Cell (w₁.comp u) (w₂.comp u)
  /-- `⊗` with an identity tensor word on the left: `U_p ⊗ c`. -/
  | whiskerL (p : Obj B) {s t : Obj B} {w₁ w₂ : Word s t} :
      E3Cell w₁ w₂ → E3Cell (Word.whiskerL p w₁) (Word.whiskerL p w₂)
  /-- `⊗` with an identity tensor word on the right: `c ⊗ U_q`. -/
  | whiskerR {s t : Obj B} {w₁ w₂ : Word s t} :
      E3Cell w₁ w₂ → (q : Obj B) → E3Cell (Word.whiskerR w₁ q) (Word.whiskerR w₂ q)
  /-- The left unitor `λ_` of `B`: `U ⊙ w ⇒ w`. -/
  | idComp {s t : Obj B} (w : Word s t) : E3Cell ((Word.id s).comp w) w
  /-- The right unitor `ρ_` of `B`: `w ⊙ U ⇒ w`. -/
  | compId {s t : Obj B} (w : Word s t) : E3Cell (w.comp (Word.id t)) w
  /-- The associator `α_` of `B`: `(u ⊙ v) ⊙ w ⇒ u ⊙ (v ⊙ w)`. -/
  | compAssoc {s t r q : Obj B} (u : Word s t) (v : Word t r) (w : Word r q) :
      E3Cell ((u.comp v).comp w) (u.comp (v.comp w))
  /-- The unit constraint `ι` of `⊗` at `(U_p, U_s)`: `U_p ⊗ U_s ⇒ U_{p⊗s}`. -/
  | whiskerLId (p s : Obj B) : E3Cell (Word.whiskerL p (Word.id s)) (Word.id (p.tensor s))
  /-- The unit constraint `ι` of `⊗` at `(U_s, U_q)`: `U_s ⊗ U_q ⇒ U_{s⊗q}`. -/
  | whiskerRId (s q : Obj B) : E3Cell (Word.whiskerR (Word.id s) q) (Word.id (s.tensor q))
  /-- The tensorator `χ` at the pairs `(U_p, u), (U_p, v)`: `(U_p ⊗ u) ⊙ (U_p ⊗ v) ⇒ U_p ⊗ (u ⊙ v)`. -/
  | whiskerLComp (p : Obj B) {s t r : Obj B} (u : Word s t) (v : Word t r) :
      E3Cell ((Word.whiskerL p u).comp (Word.whiskerL p v)) (Word.whiskerL p (u.comp v))
  /-- The tensorator `χ` at the pairs `(u, U_q), (v, U_q)`: `(u ⊗ U_q) ⊙ (v ⊗ U_q) ⇒ (u ⊙ v) ⊗ U_q`. -/
  | whiskerRComp {s t r : Obj B} (u : Word s t) (v : Word t r) (q : Obj B) :
      E3Cell ((Word.whiskerR u q).comp (Word.whiskerR v q)) (Word.whiskerR (u.comp v) q)
  /-- The interchanger of two blocks, one of them braiding-free: `(u ⊗ U_t) ⊙ (U_{s'} ⊗ v) ⇒ (U_s ⊗ v) ⊙ (u ⊗ U_{t'})`. -/
  | interchange {s s' t t' : Obj B} (u : Word s s') (v : Word t t') (h : u.braids = [] ∨ v.braids = []) :
      E3Cell ((Word.whiskerR u t).comp (Word.whiskerL s' v)) ((Word.whiskerL s v).comp (Word.whiskerR u t'))
  /-- The unit `η^a` of the adjoint equivalence `a ⊣ a•`: `U ⇒ a ⊙ a•`. -/
  | assocUnit (s t r : Obj B) : E3Cell (Word.id ((s.tensor t).tensor r)) ((Word.assoc s t r).comp (Word.assocInv s t r))
  /-- The counit `ε^a` of the adjoint equivalence `a ⊣ a•`: `a• ⊙ a ⇒ U`. -/
  | assocCounit (s t r : Obj B) : E3Cell ((Word.assocInv s t r).comp (Word.assoc s t r)) (Word.id (s.tensor (t.tensor r)))
  /-- The pentagonator `π`: `(a ⊗ U_q) ⊙ a ⊙ (U_s ⊗ a) ⇒ a ⊙ a`. -/
  | pentagon (s t r q : Obj B) :
      E3Cell ((Word.whiskerR (Word.assoc s t r) q).comp ((Word.assoc s (t.tensor r) q).comp (Word.whiskerL s (Word.assoc t r q))))
        ((Word.assoc (s.tensor t) r q).comp (Word.assoc s t (r.tensor q)))
  /-- The pseudonaturality of `a` in its first argument at `(u, U_t, U_r)`, with `ι` at `(U_t, U_r)`. -/
  | assocNatL {s s' : Obj B} (u : Word s s') (t r : Obj B) :
      E3Cell ((Word.whiskerR (Word.whiskerR u t) r).comp (Word.assoc s' t r)) ((Word.assoc s t r).comp (Word.whiskerR u (t.tensor r)))
  /-- The pseudonaturality of `a` in its middle argument at `(U_s, v, U_r)`. -/
  | assocNatM (s : Obj B) {t t' : Obj B} (v : Word t t') (r : Obj B) :
      E3Cell ((Word.whiskerR (Word.whiskerL s v) r).comp (Word.assoc s t' r)) ((Word.assoc s t r).comp (Word.whiskerL s (Word.whiskerR v r)))
  /-- The pseudonaturality of `a` in its last argument at `(U_s, U_t, w)`, with `ι` at `(U_s, U_t)`. -/
  | assocNatR (s t : Obj B) {r r' : Obj B} (w : Word r r') :
      E3Cell ((Word.whiskerL (s.tensor t) w).comp (Word.assoc s t r')) ((Word.assoc s t r).comp (Word.whiskerL s (Word.whiskerL t w)))
  /-- The pseudonaturality of `a•` in its first argument at `(u, U_t, U_r)`, with `ι` at `(U_t, U_r)`. -/
  | assocInvNatL {s s' : Obj B} (u : Word s s') (t r : Obj B) :
      E3Cell ((Word.whiskerR u (t.tensor r)).comp (Word.assocInv s' t r)) ((Word.assocInv s t r).comp (Word.whiskerR (Word.whiskerR u t) r))
  /-- The pseudonaturality of `a•` in its middle argument at `(U_s, v, U_r)`. -/
  | assocInvNatM (s : Obj B) {t t' : Obj B} (v : Word t t') (r : Obj B) :
      E3Cell ((Word.whiskerL s (Word.whiskerR v r)).comp (Word.assocInv s t' r)) ((Word.assocInv s t r).comp (Word.whiskerR (Word.whiskerL s v) r))
  /-- The pseudonaturality of `a•` in its last argument at `(U_s, U_t, w)`, with `ι` at `(U_s, U_t)`. -/
  | assocInvNatR (s t : Obj B) {r r' : Obj B} (w : Word r r') :
      E3Cell ((Word.whiskerL s (Word.whiskerL t w)).comp (Word.assocInv s t r')) ((Word.assocInv s t r).comp (Word.whiskerL (s.tensor t) w))
  /-- The pseudonaturality `b_{(u, U_t)}` of `b` at a braiding-free word `u`: `(u ⊗ U_t) ⊙ b ⇒ b ⊙ (U_t ⊗ u)`. -/
  | braidNatL {s s' : Obj B} (u : Word s s') (hu : u.braids = []) (t : Obj B) :
      E3Cell ((Word.whiskerR u t).comp (Word.braid s' t)) ((Word.braid s t).comp (Word.whiskerL t u))
  /-- The pseudonaturality `b_{(U_s, v)}` of `b` at a braiding-free word `v`: `(U_s ⊗ v) ⊙ b ⇒ b ⊙ (v ⊗ U_s)`. -/
  | braidNatR (s : Obj B) {t t' : Obj B} (v : Word t t') (hv : v.braids = []) :
      E3Cell ((Word.whiskerL s v).comp (Word.braid s t')) ((Word.braid s t).comp (Word.whiskerR v s))

/-- A template with no braiding fills to a word with no braiding: the positioned braidings of a filled word are those of the
template, filled entrywise (`Word.braids_fill`, `ThreeFoldBraidCompat.BraidsShape`), so the empty list stays empty. The side
conditions of `E3Cell.interchange`, `E3Cell.braidNatL` and `E3Cell.braidNatR` are carried through `E3Cell.fill` by it. -/
theorem Word.braids_fill_of_eq_nil (X : B) {s t : Obj (Option B)} (w : Word s t) (h : w.braids = []) :
    (w.fill X).braids = [] := by
  rw [Word.braids_fill, h]; rfl

/-- **Filling the hole of a genuine cell** (DAG node `def_e3_bookkeeping_cell` (3)): a cell between two templates over
`Option B` (words with one hole, `ThreeFoldBraidCompat.Syntax`) gives a cell between the filled words at every 0-cell `X`
on the hole, generator by generator (`Word.fill` on the words, `Obj.fill` on the tensor words; the side conditions
`braids = []` by `Word.braids_fill_of_eq_nil`). A cell written once for a template is thereby a cell at every 1-cell
carried by the hole's strand: the interface of `lem_e3_bookkeeping_cell_natural`, whose claim is the naturality square of
`(c.fill X).eval` and `(c.fill X').eval` along `Word.transport f`. -/
def E3Cell.fill (X : B) : ∀ {s t : Obj (Option B)} {w₁ w₂ : Word s t}, E3Cell w₁ w₂ → E3Cell (w₁.fill X) (w₂.fill X)
  | _, _, _, _, .refl w => .refl (w.fill X)
  | _, _, _, _, .symm c => .symm (c.fill X)
  | _, _, _, _, .trans c c' => .trans (c.fill X) (c'.fill X)
  | _, _, _, _, .compL u c => .compL (u.fill X) (c.fill X)
  | _, _, _, _, .compR c u => .compR (c.fill X) (u.fill X)
  | _, _, _, _, .whiskerL p c => .whiskerL (p.fill X) (c.fill X)
  | _, _, _, _, .whiskerR c q => .whiskerR (c.fill X) (q.fill X)
  | _, _, _, _, .idComp w => .idComp (w.fill X)
  | _, _, _, _, .compId w => .compId (w.fill X)
  | _, _, _, _, .compAssoc u v w => .compAssoc (u.fill X) (v.fill X) (w.fill X)
  | _, _, _, _, .whiskerLId p s => .whiskerLId (p.fill X) (s.fill X)
  | _, _, _, _, .whiskerRId s q => .whiskerRId (s.fill X) (q.fill X)
  | _, _, _, _, .whiskerLComp p u v => .whiskerLComp (p.fill X) (u.fill X) (v.fill X)
  | _, _, _, _, .whiskerRComp u v q => .whiskerRComp (u.fill X) (v.fill X) (q.fill X)
  | _, _, _, _, .interchange u v h =>
      .interchange (u.fill X) (v.fill X) (h.imp (Word.braids_fill_of_eq_nil X u) (Word.braids_fill_of_eq_nil X v))
  | _, _, _, _, .assocUnit s t r => .assocUnit (s.fill X) (t.fill X) (r.fill X)
  | _, _, _, _, .assocCounit s t r => .assocCounit (s.fill X) (t.fill X) (r.fill X)
  | _, _, _, _, .pentagon s t r q => .pentagon (s.fill X) (t.fill X) (r.fill X) (q.fill X)
  | _, _, _, _, .assocNatL u t r => .assocNatL (u.fill X) (t.fill X) (r.fill X)
  | _, _, _, _, .assocNatM s v r => .assocNatM (s.fill X) (v.fill X) (r.fill X)
  | _, _, _, _, .assocNatR s t w => .assocNatR (s.fill X) (t.fill X) (w.fill X)
  | _, _, _, _, .assocInvNatL u t r => .assocInvNatL (u.fill X) (t.fill X) (r.fill X)
  | _, _, _, _, .assocInvNatM s v r => .assocInvNatM (s.fill X) (v.fill X) (r.fill X)
  | _, _, _, _, .assocInvNatR s t w => .assocInvNatR (s.fill X) (t.fill X) (w.fill X)
  | _, _, _, _, .braidNatL u hu t => .braidNatL (u.fill X) (Word.braids_fill_of_eq_nil X u hu) (t.fill X)
  | _, _, _, _, .braidNatR s v hv => .braidNatR (s.fill X) (v.fill X) (Word.braids_fill_of_eq_nil X v hv)

end E3Cells

end Cattrace.BraidedMonoidalBicategory
