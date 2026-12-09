import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Syntax
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Cells
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.EvalIsCast
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.RebrSubst
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCanonical

/-!
# The braid-coherence cells `Ξ`, `Ξ'` of the 3-fold twisting map: the words

This is the first module of the set `Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.*` of DAG node
`lem_3_fold_braid_compat` (a long node in parts, `dag/README.md`): `Syntax` (upstream, hand-written: the syntactic layer
`Obj`, `Word`, `eval`, `braids`, `fill`, `hom`, `transport`, `subst`, `holes`; coord/changes/rebr_refounding.md, part S), `Words` (this
module: the formal bookkeeping cells `Cell`, `rebr` and its laws, and the four words), `SixStrand` (the cell `Ξ'`), `TenStrandA`, `TenStrandB`, `TenStrandC`, `TenStrandD1`, `TenStrandD2`, `TenStrandE1`, `TenStrandE2`, `TenStrandE3` (the eight parts of the cell `Ξ`), and the main
module `Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat` (`Ξ` assembled, the naturality statements). All but the
layer of this module are GENERATED, deterministically, by the Python generator committed in
`dag/generators/three_fold_braid_compat/` (`gen.py`: tensor and coherence words, block crossings, shared pieces;
`engine.py`: the rule steps; `gen_ten.py`: the ten-strand step sequence; `gen_all.py`: the modules), invoked as
`python3 dag/generators/three_fold_braid_compat/gen_all.py <set root>`, which rewrites every module of the set
byte-identically from this header (`header.lean`) and the step sequences; do not edit the generated parts by hand.

DAG node `lem_3_fold_braid_compat`, stated with its 2-cells constructed from the library's cells (no `sorry`
in a definition). The words are given in a small syntactic layer, `Obj` (tensor words in the strand 0-cells)
and `Word` (coherence words in `a`, `a•`, `b`, whiskering and composition), with `Word.eval` their 1-cells; the
quasistrict-trivial bookkeeping of the fully weak reading (the associators, their units, counits and
pseudonaturality, the unit constraint and the tensorator at identity pairs, the pentagonator) is the one named
`sorry` theorem `threeFoldBraid_quasistrictBookkeeping` (DAG node `lem_3_fold_braid_compat_assoc_bookkeeping`,
blocked on `coord/HUMAN.md` question 1), from which the rebracketing cells `rebr` take their data; the
naturality of `Ξ`, `Ξ'` in the 1-cells carried by the strands is stated as `sorry` theorems (the node's step 9).
Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*: the arrows `γ` of Figures 7.1 and 7.2
(`fig:symmetric_shadow`, `fig:compare_3_shadows`), which the paper does not define; the two rearrangements
`γ_1`, `γ_2` of `def_3_fold_twisting_gamma1`, `_gamma2` take their braid-coherence content from the cells here.
The model is G1's `Cattrace.Bicategory.Monoidal.CyclicShiftBraiding` (`cyclicShiftBraid`).

## The strands and the words

The ten strands of the node are explicit 0-cells `X₁ … X₁₀ : B`, in the node's order (step 1): `X₁ = c5A`,
`X₂ = c5A*`, `X₃ = c1A` (`mA` after `M`), `X₄ = c1A*`, `X₅ = ccA`, `X₆ = e8A*`, `X₇ = e8A` (`pA` after `P`),
`X₈ = ccA*`, `X₉ = ebA*`, `X₁₀ = ebA` (`nA` after `N`); in the application they are `A` or `A*`. A stacking
`[x₁, …, xₙ]` (bottom to top) is the right-bracketed tensor word `x₁ ⊗ (x₂ ⊗ (… ⊗ xₙ))`. The node's block
crossing `⟦Z ▷ W⟧` (`Z` over `W`, the braiding `b_{Z,W}` of two consecutive bundles) is the word: the
associators from the right-bracketed stacking to the bracketing `P ⊗ ((Z ⊗ W) ⊗ T)` (`P`, `T` the strands below
and above, `Z`, `W` right-bracketed; the associators move the leftmost parenthesis, `Word` `toComb`), the
braiding whiskered there, and the associators back. Composition is diagrammatic (`f ≫ g` is the node's
`f ⊙ g`); `a•` is `assocInv`.

* `tenWordJ X₁ … X₁₀ : Word (tenObjSource …) (tenObjTarget …)` and `tenStrandWordJ := (tenWordJ …).eval`: the
  word `Π_J = ⟦(3 4) ▷ (5 6 7 8)⟧ ⟦(3 4) ▷ (9 10)⟧ ⟦(1 2) ▷ (5 6 7 8)⟧ ⟦2 ▷ (9 10)⟧` of the node's step 2 (the
  braidings left by the jumps of `def_3_fold_twisting_gamma1` (5a)), from `X0 = [1, …, 10]` to
  `S = [5, 6, 7, 8, 1, 9, 10, 2, 3, 4]`.
* `tenWordC2`, `tenStrandWordC2`: the word `Π' = ⟦3 ▷ (4 5 6 7)⟧ ⟦4 ▷ (5 6 7)⟧ ⟦8 ▷ 9⟧ ⟦(1 2) ▷ (5 6)⟧
  ⟦(7 4) ▷ 3⟧ ⟦(2 3) ▷ 7⟧ ⟦(7 2 3 4) ▷ 9⟧ ⟦4 ▷ (8 10)⟧ ⟦(1 9) ▷ 7⟧ ⟦(2 3) ▷ (8 10)⟧ ⟦(1 9) ▷ 8⟧` of the node's
  step 3 (the braidings `G2⁺`, `G1` of the figure's node `C2` and the eight sink slides of its opening), same
  source and target.
* `tenStrandBraidCompat X₁ … X₁₀ : tenStrandWordJ … ≅ tenStrandWordC2 …`: the node's `Ξ` (steps 4-8).
* `sixWordJ`, `sixWordC4`, `sixStrandWordJ`, `sixStrandWordC4` (strands `X₅ … X₁₀`): the words
  `Π'_J = ⟦5 ▷ (6 7)⟧ ⟦(5 8) ▷ 9⟧` and `Π4' = ⟦5 ▷ (6 7)⟧ ⟦6 ▷ 7⟧ ⟦8 ▷ 9⟧ ⟦(6 5) ▷ 9⟧ ⟦(7 9) ▷ 6⟧` of the node's
  step 10 (the mirror pair of `def_3_fold_twisting_gamma2`), from `X4 = [5, …, 10]` to `T5 = [6, 7, 9, 5, 8, 10]`;
  `sixStrandBraidCompat : sixStrandWordJ … ≅ sixStrandWordC4 …` is the node's `Ξ'`.

## The cells

The node's rules (step 1) are the library's cells: (HR) `hexRVar₁ X Y Z : b_{X,Y⊗Z} ≅ a• ⊙ (b_{X,Y} ⊗ Z) ⊙ a ⊙
(Y ⊗ b_{X,Z}) ⊙ a•` and (HS) `hexSVar₁ X Y Z : b_{X⊗Y,Z} ≅ a ⊙ (X ⊗ b_{Y,Z}) ⊙ a• ⊙ (b_{X,Z} ⊗ Y) ⊙ a` (the hexagon
modifications `R`, `S` varied along their associators, `Cattrace.Bicategory.Monoidal.Braided`); (NB)
`braidNat f g : (f ⊗ g) ⊙ b_{X',Y'} ≅ b_{X,Y} ⊙ (g ⊗ f)` at a braiding; (ν) `syllepsis X Y : b_{X,Y} ⊙ b_{Y,X} ≅ U`;
(IC) `blockInterchange f g` (the tensorator, the Gray interchanger). Each is applied at a sub-word of a `Word`
through `tlIso`, `trIso` (`⊗` on 2-cells) and the whiskerings of `B`, after a `rebr` has brought the word to
the shape the cell reads. Everything is stated under `SyllepticMonoidalBicategoryStruct` (only the braided
structure and the components of `ν` are used), as G1's module is; `SymmetricMonoidalBicategory`, the node's
hypothesis, is an instance.

## The deferred bookkeeping

`Word.braids w` lists the braidings of a word with their positions (the strands below, the two bundles).
Two coherence words with the same source and target and the same list are the same 1-cell in the quasistrict
model (`coord/HUMAN.md` question 1, option (B): `a`, `a•` identities, `π` trivial, `b` strict on bracketings) and
are isomorphic in a braided monoidal bicategory by Gurski's coherence theorem (the free braided monoidal
bicategory on the ten strands maps to `B`; `literature/gurski-loop-spaces-coherence/src/advbmb2rev.tex`,
Theorem cohbmb2, Corollary uniqueiso2) — the 2-cell being a composite of the (E3) cells: associators, their
units, counits and pseudonaturality 2-cells, the pseudonaturality of `b` at associators, the unit constraint and
the tensorator at identity pairs, the pentagonator. This is `threeFoldBraid_quasistrictBookkeeping`, the one
`sorry` of the module, recorded by the blocked node `lem_3_fold_braid_compat_assoc_bookkeeping` (whose listed
places are its instances); `rebr w₁ w₂` takes an isomorphism from it. No proof of this project depends on
which isomorphism it provides.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

/-! ### The formal bookkeeping cells and `rebr` -/

section Words

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStruct B]

/-! `Cell`, `Cell.eval`, `threeFoldBraid_quasistrictBookkeeping` and `rebr` are in `ThreeFoldBraidCompat.Cells`; `Cell.eval_unique`,
`rebr_isCast`, `rebr_eq_cast` and the derived laws `rebr_eq_cell`, `rebr_refl`, `rebr_trans`, `rebr_symm`, `rebr_compL/R`,
`rebr_whiskerL/R` in `ThreeFoldBraidCompat.EvalIsCast` (`coord/changes/rebr_refounding.md`). -/


end Words

/-! #### What the chains use from coherence: the uniqueness of the bookkeeping cells and its consequences

The four coherence statements are made for a braided monoidal bicategory with all its axioms (Gurski's theorem assumes them;
the syntax above and the existence of a formal cell need the data only). -/

section Coherence

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- **The bookkeeping is pseudonatural in the 1-cell on the hole** (DAG node `lem_3_fold_braid_compat_assoc_bookkeeping`,
status blocked on `coord/HUMAN.md` question 1): the bookkeeping cell of two templates commutes with their pseudonaturality
2-cells `Word.transport f` in a 1-cell `f` on the hole. Each generator of a formal cell is a modification or a
pseudonaturality 2-cell of the structure (`π`, `η_a`, `ε_a` are modifications; `a_{(f,g,h)}`, `b_{(f,g)}` are the 2-cells of
pseudonatural transformations; `ι`, `χ` satisfy the pseudofunctor axioms of `⊗`), so the identity holds for every formal
cell by induction, and for `rebr` by `Cell.eval_unique`; it is also an instance of coherence with one generating 1-cell
(Gurski–Osorno, `literature/gurski-osorno-coherence-symmetric-monoidal-bicategories/`, the form stated at line 393). -/
theorem rebr_transport {X X' : B} (f : X ⟶ X') {s t : Obj (Option B)} (w₁ w₂ : Word s t)
    (h : (w₁.fill X).braids = (w₂.fill X).braids) (h' : (w₁.fill X').braids = (w₂.fill X').braids) :
    s.hom f ◁ (rebr (w₁.fill X') (w₂.fill X') h').hom ≫ (Word.transport f w₂).hom =
      (Word.transport f w₁).hom ≫ (rebr (w₁.fill X) (w₂.fill X) h).hom ▷ t.hom f := by
  have hT := Word.transport_heq_of_braids_eq f w₁ w₂ (Word.braids_eq_of_fill_braids_eq X w₁ w₂ h)
  rw [rebr_eq_cast, rebr_eq_cast, eqToIso.hom, eqToIso.hom, Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight]
  exact eqToHom_comp_eq_comp_eqToHom_of_heq _ _ hT

end Coherence

/-! ### The six-strand words of part (ii)

The generated pieces: a block crossing `⟦Z ▷ W⟧` is the associators from the right-bracketed stacking to the
bracketing `P ⊗ ((Z ⊗ W) ⊗ T)` (`toComb`, the leftmost parenthesis moved inwards), the whiskered braiding, the
associators back; sub-words are shared. -/

section Pieces

variable {B : Type u} [Bicategory.{w, v} B]

/-- a piece of a coherence word (generated) -/
abbrev wp0 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.atom X₇) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉)
    (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp1 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)) (Obj.tensor (Obj.atom X₈)
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp2 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇))) (Obj.tensor
    (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp3 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)) (Obj.atom X₅) (Obj.tensor (Obj.atom X₈)
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp4 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.atom X₇) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₈)
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wp5 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (Word.whiskerL (Obj.atom X₅) (wp0 X₅ X₆ X₇ X₈ X₉ X₁₀)) (wp1 X₅ X₆ X₇ X₈ X₉
    X₁₀)) (Word.comp (wp2 X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wp3 X₅ X₆ X₇ X₈ X₉ X₁₀) (wp4 X₅ X₆ X₇
    X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp6 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.assocInv (Obj.atom X₅) (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)))
    (Word.assocInv (Obj.tensor (Obj.atom X₅) (Obj.atom X₈)) (Obj.atom X₉) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wp7 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.atom X₇) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₅)
    (Obj.atom X₈)) (Obj.atom X₉)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wp8 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₆) (Word.whiskerL (Obj.atom X₇) (wp6 X₅ X₆ X₇ X₈ X₉ X₁₀)))
    (wp7 X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wp9 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)) (Word.whiskerR (Word.braid (Obj.tensor
    (Obj.atom X₅) (Obj.atom X₈)) (Obj.atom X₉)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wp10 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.atom X₇) (Obj.tensor (Obj.tensor (Obj.atom X₉) (Obj.tensor
    (Obj.atom X₅) (Obj.atom X₈))) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wp11 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.assoc (Obj.atom X₉) (Obj.tensor (Obj.atom X₅) (Obj.atom X₈)) (Obj.atom X₁₀))
    (Word.whiskerL (Obj.atom X₉) (Word.assoc (Obj.atom X₅) (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp12 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wp10 X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₆) (Word.whiskerL (Obj.atom X₇)
    (wp11 X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp13 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wp5 X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wp8 X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wp9 X₅ X₆ X₇
    X₈ X₉ X₁₀) (wp12 X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp14 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.atom X₇) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₈)
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wp15 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.atom X₆) (Obj.atom X₇)) (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wp16 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₇) (Obj.atom X₆) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₈)
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wp17 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₆) (Word.whiskerL (Obj.atom X₅) (Word.assocInv (Obj.atom X₈) (Obj.atom
    X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp18 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.atom X₅) (Obj.tensor (Obj.tensor (Obj.atom X₈) (Obj.atom X₉))
    (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wp19 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₇) (Obj.tensor (Obj.atom X₆) (Obj.atom X₅)) (Obj.tensor (Obj.tensor
    (Obj.atom X₈) (Obj.atom X₉)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wp20 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₇) (Word.comp (wp17 X₅ X₆ X₇ X₈ X₉ X₁₀) (wp18 X₅ X₆ X₇ X₈
    X₉ X₁₀))) (wp19 X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wp21 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₆) (Obj.atom X₅)))
    (Word.whiskerR (Word.braid (Obj.atom X₈) (Obj.atom X₉)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wp22 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₇) (Obj.tensor (Obj.atom X₆) (Obj.atom X₅)) (Obj.tensor (Obj.tensor
    (Obj.atom X₉) (Obj.atom X₈)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wp23 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₆) (Word.whiskerL (Obj.atom X₅) (Word.assoc (Obj.atom X₉) (Obj.atom
    X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp24 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.assoc (Obj.atom X₆) (Obj.atom X₅) (Obj.tensor (Obj.tensor (Obj.atom X₉)
    (Obj.atom X₈)) (Obj.atom X₁₀))) (wp23 X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wp25 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wp21 X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wp22 X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL
    (Obj.atom X₇) (wp24 X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp26 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.atom X₅) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈)
    (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp27 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom X₆) (Obj.atom X₅)) (Obj.atom X₉) (Obj.tensor (Obj.atom X₈)
    (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wp28 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom X₆) (Obj.atom X₅)) (Obj.atom X₉)) (Obj.tensor
    (Obj.atom X₈) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wp29 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₉) (Word.assoc (Obj.atom X₆) (Obj.atom X₅) (Obj.tensor (Obj.atom X₈)
    (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp30 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.assoc (Obj.atom X₉) (Obj.tensor (Obj.atom X₆) (Obj.atom X₅)) (Obj.tensor
    (Obj.atom X₈) (Obj.atom X₁₀))) (wp29 X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wp31 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₇) (wp28 X₅ X₆ X₇ X₈ X₉ X₁₀)) (Word.whiskerL (Obj.atom X₇)
    (wp30 X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wp32 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₇) (Word.comp (wp26 X₅ X₆ X₇ X₈ X₉ X₁₀) (wp27 X₅ X₆ X₇ X₈
    X₉ X₁₀))) (wp31 X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wp33 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₇) (Obj.atom X₉) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₅)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wp34 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom X₇) (Obj.atom X₉)) (Obj.atom X₆) (Obj.tensor (Obj.atom X₅)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp35 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom X₇) (Obj.atom X₉)) (Obj.atom X₆)) (Obj.tensor
    (Obj.atom X₅) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp36 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₉)) (Obj.tensor (Obj.atom X₅)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp37 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₆) (Word.assoc (Obj.atom X₇) (Obj.atom X₉) (Obj.tensor (Obj.atom X₅)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wp38 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (wp33 X₅ X₆ X₇ X₈ X₉ X₁₀) (wp34 X₅ X₆ X₇ X₈ X₉ X₁₀)) (Word.comp (wp35 X₅
    X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wp36 X₅ X₆ X₇ X₈ X₉ X₁₀) (wp37 X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wp39 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (wp20 X₅ X₆ X₇ X₈ X₉ X₁₀) (wp25 X₅ X₆ X₇ X₈ X₉ X₁₀)) (Word.comp (wp32 X₅
    X₆ X₇ X₈ X₉ X₁₀) (wp38 X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wp40 (X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (wp14 X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wp15 X₅ X₆ X₇ X₈ X₉ X₁₀) (wp16 X₅ X₆
    X₇ X₈ X₉ X₁₀))) (wp39 X₅ X₆ X₇ X₈ X₉ X₁₀))

end Pieces

section SixStrandWords

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]
variable (X₅ X₆ X₇ X₈ X₉ X₁₀ : B)

/-- The stacking `X4 = [5, 6, 7, 8, 9, 10]` (`[ccA, e8A*, e8A, ccA*, ebA*, ebA]`) as a tensor word. -/
abbrev sixObjSource : Obj B := (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))))

/-- The stacking `T5 = [6, 7, 9, 5, 8, 10]` as a tensor word. -/
abbrev sixObjTarget : Obj B := (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))))

/-- `Π'_J = ⟦5 ▷ (6 7)⟧ ⟦(5 8) ▷ 9⟧ : X4 → T5` as a coherence word (the node's step 10, part (ii): the braidings left by the two jumps of `def_3_fold_twisting_gamma2` (3'a), `E*_8` over `ccA` and `C_c` under `ebA*`). -/
def sixWordJ : Word (sixObjSource X₅ X₆ X₇ X₈ X₉ X₁₀) (sixObjTarget X₅ X₆ X₇ X₈ X₉ X₁₀) :=
(wp13 X₅ X₆ X₇ X₈ X₉ X₁₀)

/-- `Π4' = ⟦5 ▷ (6 7)⟧ ⟦6 ▷ 7⟧ ⟦8 ▷ 9⟧ ⟦(6 5) ▷ 9⟧ ⟦(7 9) ▷ 6⟧ : X4 → T5` as a coherence word (the node's step 10: `G2`, `G1` of the figure's node `C4` and the two sink slides (t1), (t2) of its opening (1')). -/
def sixWordC4 : Word (sixObjSource X₅ X₆ X₇ X₈ X₉ X₁₀) (sixObjTarget X₅ X₆ X₇ X₈ X₉ X₁₀) :=
(Word.comp (wp5 X₅ X₆ X₇ X₈ X₉ X₁₀) (wp40 X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- The stacking `X4` as a 0-cell, `X₅ ⊗ (X₆ ⊗ (X₇ ⊗ (X₈ ⊗ (X₉ ⊗ X₁₀))))`. -/
abbrev sixStrandStackSource : B := (sixObjSource X₅ X₆ X₇ X₈ X₉ X₁₀).eval

/-- The stacking `T5` as a 0-cell, `X₆ ⊗ (X₇ ⊗ (X₉ ⊗ (X₅ ⊗ (X₈ ⊗ X₁₀))))`. -/
abbrev sixStrandStackTarget : B := (sixObjTarget X₅ X₆ X₇ X₈ X₉ X₁₀).eval

/-- The 1-cell `Π'_J : X4 ⟶ T5` of the node's step 10 (part (ii)): `(sixWordJ …).eval`, `⟦5 ▷ (6 7)⟧` through the
bracketing `(5 ⊗ (6 ⊗ 7)) ⊗ (8 ⊗ (9 ⊗ 10))`, then `⟦(5 8) ▷ 9⟧` through `6 ⊗ (7 ⊗ (((5 ⊗ 8) ⊗ 9) ⊗ 10))`. -/
abbrev sixStrandWordJ : sixStrandStackSource X₅ X₆ X₇ X₈ X₉ X₁₀ ⟶ sixStrandStackTarget X₅ X₆ X₇ X₈ X₉ X₁₀ := (sixWordJ X₅ X₆ X₇ X₈ X₉ X₁₀).eval

/-- The 1-cell `Π4' : X4 ⟶ T5` of the node's step 10: `(sixWordC4 …).eval`. -/
abbrev sixStrandWordC4 : sixStrandStackSource X₅ X₆ X₇ X₈ X₉ X₁₀ ⟶ sixStrandStackTarget X₅ X₆ X₇ X₈ X₉ X₁₀ := (sixWordC4 X₅ X₆ X₇ X₈ X₉ X₁₀).eval

example : sixStrandStackSource X₅ X₆ X₇ X₈ X₉ X₁₀ = X₅ ⊗ (X₆ ⊗ (X₇ ⊗ (X₈ ⊗ (X₉ ⊗ X₁₀)))) := rfl
example : sixStrandStackTarget X₅ X₆ X₇ X₈ X₉ X₁₀ = X₆ ⊗ (X₇ ⊗ (X₉ ⊗ (X₅ ⊗ (X₈ ⊗ X₁₀)))) := rfl

end SixStrandWords

/-! ### The ten-strand words of part (i) (generated pieces as above) -/

section Pieces

variable {B : Type u} [Bicategory.{w, v} B]

/-- a piece of a coherence word (generated) -/
abbrev wq0 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₆) (Word.assocInv (Obj.atom X₇) (Obj.atom X₈) (Obj.tensor (Obj.atom
    X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq1 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)) (Obj.tensor (Obj.atom X₉)
    (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq2 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₅) (Word.comp (wq0 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq1 X₁ X₂ X₃ X₄ X₅
    X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq3 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq4 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₄) (Word.comp (wq2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq3 X₁ X₂ X₃ X₄ X₅
    X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq5 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₃) (Obj.atom X₄) (Obj.tensor (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))) (Obj.tensor (Obj.atom X₉) (Obj.atom
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq6 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₃) (wq4 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq5 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq7 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)) (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))) (Obj.tensor (Obj.atom X₉) (Obj.atom
    X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq8 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₂) (Word.comp (wq6 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq7 X₁ X₂ X₃ X₄ X₅
    X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq9 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₁) (Obj.atom X₂) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₃)
    (Obj.atom X₄)) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇)
    (Obj.atom X₈))))) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq10 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₁) (wq8 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq9 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq11 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)) (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))))

/-- a piece of a coherence word (generated) -/
abbrev wq12 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)) (Word.whiskerR (wq11 X₁ X₂ X₃ X₄ X₅ X₆
    X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq13 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₁) (Obj.atom X₂) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₅)
    (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))) (Obj.tensor (Obj.atom
    X₃) (Obj.atom X₄))) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq14 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇)
    (Obj.atom X₈)))) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)) (Obj.tensor (Obj.atom X₉)
    (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq15 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)) (Obj.tensor (Obj.atom X₉) (Obj.atom
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq16 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)) (Obj.tensor (Obj.tensor
    (Obj.atom X₃) (Obj.atom X₄)) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq17 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₇) (Obj.atom X₈) (Obj.tensor (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq18 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₈) (Word.assoc (Obj.atom X₃) (Obj.atom X₄) (Obj.tensor (Obj.atom X₉)
    (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq19 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq17 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₇) (wq18 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq20 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq16 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₆) (wq19 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq21 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq15 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq20 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq22 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₂) (Word.comp (wq14 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq21 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq23 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq13 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₁) (wq22 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq24 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq10 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq12 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq23 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq25 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₈) (Word.assocInv (Obj.atom X₃) (Obj.atom X₄) (Obj.tensor (Obj.atom
    X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq26 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₇) (Obj.atom X₈) (Obj.tensor (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq27 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₇) (wq25 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq26 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq28 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)) (Obj.tensor (Obj.tensor
    (Obj.atom X₃) (Obj.atom X₄)) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq29 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₆) (wq27 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq28 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq30 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)) (Obj.tensor (Obj.atom X₉) (Obj.atom
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq31 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₅) (wq29 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq30 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq32 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₂) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor
    (Obj.atom X₇) (Obj.atom X₈)))) (Obj.tensor (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq33 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₂) (wq31 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq32 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq34 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₁) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈))))) (Obj.tensor (Obj.tensor (Obj.atom
    X₃) (Obj.atom X₄)) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq35 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₁) (wq33 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq34 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq36 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom X₁) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₅)
    (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))))) (Word.braid
    (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq37 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₁) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈))))) (Obj.tensor (Obj.tensor (Obj.atom
    X₉) (Obj.atom X₁₀)) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq38 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₂) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor
    (Obj.atom X₇) (Obj.atom X₈)))) (Obj.tensor (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))
    (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq39 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)) (Obj.tensor (Obj.atom X₃) (Obj.atom
    X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq40 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)) (Obj.tensor (Obj.tensor
    (Obj.atom X₉) (Obj.atom X₁₀)) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq41 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₇) (Obj.atom X₈) (Obj.tensor (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))
    (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq42 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₈) (Word.assoc (Obj.atom X₉) (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₃)
    (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq43 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq41 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₇) (wq42 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq44 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq40 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₆) (wq43 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq45 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq39 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq44 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq46 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq38 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₂) (wq45 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq47 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq37 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₁) (wq46 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq48 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq35 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq36 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq47 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq49 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₇) (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₁₀)
    (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev wq50 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev wq51 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₆) (wq49 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq50 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq52 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))
    (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₃) (Obj.atom
    X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev wq53 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₅) (wq51 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq52 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq54 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₁) (Obj.atom X₂) (Obj.tensor (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq55 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₁) (Word.whiskerL (Obj.atom X₂) (wq53 X₁ X₂ X₃ X₄ X₅ X₆ X₇
    X₈ X₉ X₁₀))) (wq54 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq56 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)) (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev wq57 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)) (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))))

/-- a piece of a coherence word (generated) -/
abbrev wq58 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (wq57 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom X₉) (Obj.tensor
    (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev wq59 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇)
    (Obj.atom X₈)))) (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev wq60 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)) (Obj.tensor (Obj.atom X₉) (Obj.tensor
    (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq61 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.atom X₈)) (Obj.tensor (Obj.tensor
    (Obj.atom X₁) (Obj.atom X₂)) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₁₀)
    (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq62 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₇) (Obj.atom X₈) (Obj.tensor (Obj.tensor (Obj.atom X₁) (Obj.atom X₂))
    (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₃) (Obj.atom
    X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq63 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₁) (Obj.atom X₂) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₁₀)
    (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev wq64 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq62 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₇) (Word.whiskerL
    (Obj.atom X₈) (wq63 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq65 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq61 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₆) (wq64 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq66 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq60 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq65 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq67 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq58 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq59 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq66 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq68 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (wq55 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq56 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀)) (wq67 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq69 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₂) (Word.assocInv (Obj.atom X₉) (Obj.atom X₁₀) (Obj.tensor (Obj.atom
    X₃) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq70 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₂) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)) (Obj.tensor (Obj.atom X₃)
    (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq71 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₁) (Word.comp (wq69 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq70 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq72 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₈) (Obj.atom X₁) (Obj.tensor (Obj.tensor (Obj.atom X₂) (Obj.tensor
    (Obj.atom X₉) (Obj.atom X₁₀))) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq73 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₈) (wq71 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq72 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq74 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₇) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁)) (Obj.tensor (Obj.tensor
    (Obj.atom X₂) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))) (Obj.tensor (Obj.atom X₃) (Obj.atom
    X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq75 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₇) (wq73 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq74 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq76 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁)))
    (Obj.tensor (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))) (Obj.tensor
    (Obj.atom X₃) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq77 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₆) (wq75 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq76 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq78 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor
    (Obj.atom X₈) (Obj.atom X₁)))) (Obj.tensor (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom
    X₉) (Obj.atom X₁₀))) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq79 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₅) (wq77 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq78 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq80 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.atom X₂) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))) (Obj.tensor
    (Obj.atom X₃) (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq81 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁))))) (wq80 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq82 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor
    (Obj.atom X₈) (Obj.atom X₁)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₉) (Obj.atom
    X₁₀)) (Obj.atom X₂)) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq83 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)) (Obj.atom X₂)) (Obj.tensor
    (Obj.atom X₃) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq84 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₇) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁)) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)) (Obj.atom X₂)) (Obj.tensor (Obj.atom X₃) (Obj.atom
    X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq85 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₈) (Obj.atom X₁) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₉)
    (Obj.atom X₁₀)) (Obj.atom X₂)) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq86 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.assoc (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)) (Obj.atom X₂) (Obj.tensor
    (Obj.atom X₃) (Obj.atom X₄))) (Word.assoc (Obj.atom X₉) (Obj.atom X₁₀) (Obj.tensor (Obj.atom
    X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev wq87 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq85 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₈) (Word.whiskerL
    (Obj.atom X₁) (wq86 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq88 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq84 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₇) (wq87 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq89 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq83 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₆) (wq88 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq90 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq82 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq89 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq91 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq79 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq81 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq90 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq92 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq48 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq68 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq91 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq93 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.atom X₇) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉)
    (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq94 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)) (Obj.tensor (Obj.atom X₈)
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq95 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₅) (wq93 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq94 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq96 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₄) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)))
    (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq97 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₄) (wq95 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq96 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq98 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₃) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₆) (Obj.atom X₇)))) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq99 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₃) (wq97 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq98 X₁ X₂ X₃ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq100 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₁) (Obj.atom X₂) (Obj.tensor (Obj.tensor (Obj.atom X₃) (Obj.tensor
    (Obj.atom X₄) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)))))
    (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq101 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₁) (Word.whiskerL (Obj.atom X₂) (wq99 X₁ X₂ X₃ X₄ X₅ X₆ X₇
    X₈ X₉ X₁₀))) (wq100 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq102 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.atom X₃) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₆) (Obj.atom X₇)))))

/-- a piece of a coherence word (generated) -/
abbrev wq103 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (wq102 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom X₈) (Obj.tensor
    (Obj.atom X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq104 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₁) (Obj.atom X₂) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₄)
    (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)))) (Obj.atom X₃))
    (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq105 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆)
    (Obj.atom X₇)))) (Obj.atom X₃) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq106 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₄) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)))
    (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq107 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)) (Obj.tensor (Obj.atom X₃)
    (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq108 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.atom X₇) (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₈)
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq109 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq107 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq108 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq110 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq106 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₄) (wq109 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq111 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₂) (Word.comp (wq105 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq110 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq112 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq104 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₁) (wq111 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq113 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)) (wq103 X₁ X₂ X₃ X₄ X₅ X₆ X₇
    X₈ X₉ X₁₀)) (wq112 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq114 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.atom X₇) (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₈)
    (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq115 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)) (Obj.tensor (Obj.atom X₃)
    (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq116 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₅) (wq114 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq115 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq117 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₄) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)))
    (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq118 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₄) (wq116 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq117 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq119 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₁) (Obj.atom X₂) (Obj.tensor (Obj.tensor (Obj.atom X₄) (Obj.tensor
    (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)))) (Obj.tensor (Obj.atom X₃)
    (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev wq120 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₁) (Word.whiskerL (Obj.atom X₂) (wq118 X₁ X₂ X₃ X₄ X₅ X₆ X₇
    X₈ X₉ X₁₀))) (wq119 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq121 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.atom X₄) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆)
    (Obj.atom X₇)))) (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom
    X₉) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq122 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₁) (Obj.atom X₂) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₅)
    (Obj.tensor (Obj.atom X₆) (Obj.atom X₇))) (Obj.atom X₄)) (Obj.tensor (Obj.atom X₃)
    (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev wq123 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇))) (Obj.atom X₄)
    (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq124 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)) (Obj.tensor (Obj.atom X₄)
    (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom
    X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev wq125 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₃)
    (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev wq126 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq124 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq125 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq127 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₂) (Word.comp (wq123 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq126 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq128 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq122 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₁) (wq127 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq129 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)) (wq121 X₁ X₂ X₃ X₄ X₅ X₆ X₇
    X₈ X₉ X₁₀)) (wq128 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq130 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₄) (Word.whiskerL (Obj.atom X₃) (Word.assocInv (Obj.atom X₈) (Obj.atom
    X₉) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq131 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₄) (Obj.atom X₃) (Obj.tensor (Obj.tensor (Obj.atom X₈) (Obj.atom X₉))
    (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq132 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₇) (Word.comp (wq130 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq131 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq133 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.atom X₃)) (Obj.tensor (Obj.tensor
    (Obj.atom X₈) (Obj.atom X₉)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq134 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₆) (Word.comp (wq132 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq133 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq135 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.atom X₃)))
    (Obj.tensor (Obj.tensor (Obj.atom X₈) (Obj.atom X₉)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq136 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₅) (Word.comp (wq134 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq135 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq137 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor
    (Obj.atom X₄) (Obj.atom X₃)))) (Obj.tensor (Obj.tensor (Obj.atom X₈) (Obj.atom X₉))
    (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq138 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₂) (Word.comp (wq136 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq137 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq139 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₂) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor
    (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.atom X₃))))) (Obj.tensor (Obj.tensor (Obj.atom
    X₈) (Obj.atom X₉)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq140 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₁) (Word.comp (wq138 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq139 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq141 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₁) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.atom X₃))))))
    (Obj.tensor (Obj.tensor (Obj.atom X₈) (Obj.atom X₉)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq142 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom X₁) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₅)
    (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.atom
    X₃))))))) (Word.whiskerR (Word.braid (Obj.atom X₈) (Obj.atom X₉)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq143 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₁) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₅) (Obj.tensor
    (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.atom X₃))))))
    (Obj.tensor (Obj.tensor (Obj.atom X₉) (Obj.atom X₈)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq144 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₂) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor
    (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.atom X₃))))) (Obj.tensor (Obj.tensor (Obj.atom
    X₉) (Obj.atom X₈)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq145 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor
    (Obj.atom X₄) (Obj.atom X₃)))) (Obj.tensor (Obj.tensor (Obj.atom X₉) (Obj.atom X₈))
    (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq146 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.atom X₃)))
    (Obj.tensor (Obj.tensor (Obj.atom X₉) (Obj.atom X₈)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq147 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.atom X₃)) (Obj.tensor (Obj.tensor
    (Obj.atom X₉) (Obj.atom X₈)) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq148 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₄) (Word.whiskerL (Obj.atom X₃) (Word.assoc (Obj.atom X₉) (Obj.atom
    X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq149 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.assoc (Obj.atom X₄) (Obj.atom X₃) (Obj.tensor (Obj.tensor (Obj.atom X₉)
    (Obj.atom X₈)) (Obj.atom X₁₀))) (wq148 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq150 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq147 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₇) (wq149 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq151 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq146 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₆) (wq150 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq152 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq145 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq151 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq153 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq144 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₂) (wq152 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq154 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq143 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₁) (wq153 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq155 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (wq140 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq141 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀)) (Word.comp (wq142 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq154 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq156 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄)
    (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom
    X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev wq157 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₁) (Obj.atom X₂) (Obj.tensor (Obj.tensor (Obj.atom X₅) (Obj.atom X₆))
    (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₃) (Obj.tensor
    (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev wq158 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₁) (Word.whiskerL (Obj.atom X₂) (wq156 X₁ X₂ X₃ X₄ X₅ X₆ X₇
    X₈ X₉ X₁₀))) (wq157 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq159 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)) (Obj.tensor (Obj.atom X₅) (Obj.atom X₆))
    (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₃) (Obj.tensor
    (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev wq160 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)) (Obj.tensor (Obj.atom X₅)
    (Obj.atom X₆))) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom
    X₃) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev wq161 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom X₅) (Obj.atom X₆)) (Obj.tensor (Obj.atom X₁) (Obj.atom X₂))
    (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₃) (Obj.tensor
    (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev wq162 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.atom X₆) (Obj.tensor (Obj.tensor (Obj.atom X₁) (Obj.atom X₂))
    (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₃) (Obj.tensor
    (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev wq163 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₁) (Obj.atom X₂) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄)
    (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom
    X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev wq164 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq162 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (Word.whiskerL
    (Obj.atom X₆) (wq163 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq165 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq160 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq161 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq164 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq166 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (wq158 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq159 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀)) (wq165 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq167 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₇) (Obj.atom X₄) (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq168 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom X₇) (Obj.atom X₄)) (Obj.atom X₃) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq169 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₂) (Word.comp (wq167 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq168 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq170 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₁) (Obj.atom X₂) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₇)
    (Obj.atom X₄)) (Obj.atom X₃)) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq171 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₁) (wq169 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq170 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq172 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom X₇) (Obj.atom X₄)) (Obj.atom X₃)) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq173 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₆) (wq171 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq172 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq174 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₇) (Obj.atom X₄)) (Obj.atom X₃)) (Obj.tensor
    (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq175 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₅) (wq173 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq174 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq176 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom X₇) (Obj.atom X₄)) (Obj.atom X₃)) (Obj.tensor
    (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq177 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₁)
    (Obj.atom X₂)))) (wq176 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq178 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)))
    (Obj.tensor (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₇) (Obj.atom X₄))) (Obj.tensor
    (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq179 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.tensor (Obj.atom X₁) (Obj.atom X₂)) (Obj.tensor (Obj.tensor
    (Obj.atom X₃) (Obj.tensor (Obj.atom X₇) (Obj.atom X₄))) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq180 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₁) (Obj.atom X₂) (Obj.tensor (Obj.tensor (Obj.atom X₃) (Obj.tensor
    (Obj.atom X₇) (Obj.atom X₄))) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq181 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₃) (Obj.tensor (Obj.atom X₇) (Obj.atom X₄)) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq182 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₃) (Word.assoc (Obj.atom X₇) (Obj.atom X₄) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq183 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₂) (Word.comp (wq181 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq182 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq184 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq180 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₁) (wq183 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq185 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq179 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₆) (wq184 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq186 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq178 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq185 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq187 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq175 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq177 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq186 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq188 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₂) (Obj.atom X₃) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₄)
    (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev wq189 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)) (Obj.atom X₇) (Obj.tensor (Obj.atom X₄)
    (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq190 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₁) (Word.comp (wq188 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq189 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq191 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.atom X₁) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₂)
    (Obj.atom X₃)) (Obj.atom X₇)) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev wq192 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₆) (wq190 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq191 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq193 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₁)) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)) (Obj.atom X₇)) (Obj.tensor (Obj.atom X₄)
    (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev wq194 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₅) (wq192 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq193 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq195 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)) (Obj.atom X₇)) (Obj.tensor
    (Obj.atom X₄) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq196 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₁))) (wq195 X₁ X₂
    X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq197 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₁)) (Obj.tensor (Obj.tensor
    (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃))) (Obj.tensor (Obj.atom X₄)
    (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev wq198 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.atom X₁) (Obj.tensor (Obj.tensor (Obj.atom X₇) (Obj.tensor
    (Obj.atom X₂) (Obj.atom X₃))) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev wq199 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)) (Obj.tensor (Obj.atom X₄)
    (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq200 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₂) (Obj.atom X₃) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev wq201 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq199 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₇) (wq200 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq202 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq198 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₆) (Word.whiskerL
    (Obj.atom X₁) (wq201 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq203 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq197 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq202 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq204 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq194 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq196 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq203 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq205 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₃) (Obj.atom X₄) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈)
    (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq206 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)) (Obj.tensor (Obj.atom X₉)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq207 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₂) (wq205 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq206 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq208 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))
    (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq209 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₇) (wq207 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq208 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq210 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃)
    (Obj.atom X₄)))) (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq211 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₁) (Word.comp (wq209 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq210 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq212 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.atom X₁) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₇)
    (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))) (Obj.atom X₉))
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq213 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₆) (wq211 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq212 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq214 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₁)) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom
    X₄)))) (Obj.atom X₉)) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq215 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₅) (wq213 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq214 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq216 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃)
    (Obj.atom X₄)))) (Obj.atom X₉))

/-- a piece of a coherence word (generated) -/
abbrev wq217 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₁)))
    (Word.whiskerR (wq216 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom X₈) (Obj.atom
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq218 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₁)) (Obj.tensor (Obj.tensor
    (Obj.atom X₉) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃)
    (Obj.atom X₄))))) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq219 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.atom X₁) (Obj.tensor (Obj.tensor (Obj.atom X₉) (Obj.tensor
    (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))))
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq220 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₉) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.tensor
    (Obj.atom X₃) (Obj.atom X₄)))) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq221 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq222 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₂) (Word.assoc (Obj.atom X₃) (Obj.atom X₄) (Obj.tensor (Obj.atom X₈)
    (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq223 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.assoc (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)) (Obj.tensor
    (Obj.atom X₈) (Obj.atom X₁₀))) (wq222 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq224 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq221 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₇) (wq223 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq225 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq220 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₉) (wq224 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq226 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq219 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₆) (Word.whiskerL
    (Obj.atom X₁) (wq225 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq227 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq218 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq226 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq228 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq215 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq217 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq227 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq229 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₂) (Obj.atom X₃) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₈)
    (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq230 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)) (Obj.tensor (Obj.atom X₄)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq231 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₇) (wq229 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq230 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq232 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₉) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)))
    (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq233 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₉) (wq231 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq232 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq234 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₁) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₇) (Obj.tensor
    (Obj.atom X₂) (Obj.atom X₃)))) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₈) (Obj.atom
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq235 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₁) (wq233 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq234 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq236 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.tensor (Obj.atom X₁) (Obj.tensor (Obj.atom X₉) (Obj.tensor
    (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃))))) (Obj.tensor (Obj.atom X₄)
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq237 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₆) (wq235 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq236 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq238 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₁) (Obj.tensor
    (Obj.atom X₉) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃))))))
    (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq239 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₅) (wq237 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq238 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq240 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₁)
    (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.atom
    X₃))))))) (Word.braid (Obj.atom X₄) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq241 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₁) (Obj.tensor
    (Obj.atom X₉) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃))))))
    (Obj.tensor (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)) (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq242 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.tensor (Obj.atom X₁) (Obj.tensor (Obj.atom X₉) (Obj.tensor
    (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃))))) (Obj.tensor (Obj.tensor (Obj.atom
    X₈) (Obj.atom X₁₀)) (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq243 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₁) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₇) (Obj.tensor
    (Obj.atom X₂) (Obj.atom X₃)))) (Obj.tensor (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))
    (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq244 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₉) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)))
    (Obj.tensor (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)) (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq245 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₇) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)) (Obj.tensor (Obj.tensor
    (Obj.atom X₈) (Obj.atom X₁₀)) (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq246 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₂) (Word.whiskerL (Obj.atom X₃) (Word.assoc (Obj.atom X₈) (Obj.atom
    X₁₀) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq247 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.assoc (Obj.atom X₂) (Obj.atom X₃) (Obj.tensor (Obj.tensor (Obj.atom X₈)
    (Obj.atom X₁₀)) (Obj.atom X₄))) (wq246 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq248 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq245 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₇) (wq247 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq249 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq244 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₉) (wq248 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq250 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq243 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₁) (wq249 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq251 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq242 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₆) (wq250 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq252 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq241 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq251 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq253 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq239 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq240 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq252 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq254 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₁) (Obj.atom X₉) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₂)
    (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₁₀) (Obj.atom
    X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev wq255 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom X₁) (Obj.atom X₉)) (Obj.atom X₇) (Obj.tensor (Obj.atom X₂)
    (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₁₀) (Obj.atom
    X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq256 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₆) (Word.comp (wq254 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq255 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq257 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.atom X₆) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₁)
    (Obj.atom X₉)) (Obj.atom X₇)) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃)
    (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₁₀) (Obj.atom X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev wq258 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₅) (wq256 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq257 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq259 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom X₁) (Obj.atom X₉)) (Obj.atom X₇)) (Obj.tensor
    (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₁₀)
    (Obj.atom X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq260 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.atom X₆) (Obj.tensor (Obj.tensor (Obj.atom X₇) (Obj.tensor
    (Obj.atom X₁) (Obj.atom X₉))) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃)
    (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₁₀) (Obj.atom X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev wq261 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₇) (Obj.tensor (Obj.atom X₁) (Obj.atom X₉)) (Obj.tensor (Obj.atom X₂)
    (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₁₀) (Obj.atom
    X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq262 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₁) (Obj.atom X₉) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃)
    (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₁₀) (Obj.atom X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq263 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq261 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₇) (wq262 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq264 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq260 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (Word.whiskerL
    (Obj.atom X₆) (wq263 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq265 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom X₅) (Obj.atom X₆)) (wq259 X₁ X₂ X₃ X₄ X₅ X₆ X₇
    X₈ X₉ X₁₀)) (wq264 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq266 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₂) (Word.whiskerL (Obj.atom X₃) (Word.assocInv (Obj.atom X₈) (Obj.atom
    X₁₀) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq267 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₂) (Obj.atom X₃) (Obj.tensor (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))
    (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq268 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)) (Obj.tensor (Obj.atom X₈) (Obj.atom
    X₁₀)) (Obj.atom X₄))

/-- a piece of a coherence word (generated) -/
abbrev wq269 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (wq266 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq267 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀)) (wq268 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq270 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₁) (Obj.atom X₉) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₂)
    (Obj.atom X₃)) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))) (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq271 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₁) (Word.whiskerL (Obj.atom X₉) (wq269 X₁ X₂ X₃ X₄ X₅ X₆ X₇
    X₈ X₉ X₁₀))) (wq270 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq272 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₇) (Obj.tensor (Obj.atom X₁) (Obj.atom X₉)) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)))
    (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq273 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₇) (wq271 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq272 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq274 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₁) (Obj.atom X₉)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)) (Obj.tensor (Obj.atom X₈)
    (Obj.atom X₁₀))) (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq275 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₆) (wq273 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq274 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq276 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor
    (Obj.atom X₁) (Obj.atom X₉)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₂) (Obj.atom
    X₃)) (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀))) (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq277 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₅) (wq275 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq276 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq278 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)) (Obj.tensor (Obj.atom X₈)
    (Obj.atom X₁₀))) (Obj.atom X₄))

/-- a piece of a coherence word (generated) -/
abbrev wq279 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇)
    (Obj.tensor (Obj.atom X₁) (Obj.atom X₉))))) (wq278 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq280 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor
    (Obj.atom X₁) (Obj.atom X₉)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₈) (Obj.atom
    X₁₀)) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃))) (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq281 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₁) (Obj.atom X₉)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)) (Obj.tensor (Obj.atom X₂)
    (Obj.atom X₃))) (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq282 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₇) (Obj.tensor (Obj.atom X₁) (Obj.atom X₉)) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃)))
    (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq283 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₁) (Obj.atom X₉) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₈)
    (Obj.atom X₁₀)) (Obj.tensor (Obj.atom X₂) (Obj.atom X₃))) (Obj.atom X₄)))

/-- a piece of a coherence word (generated) -/
abbrev wq284 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₈) (Word.whiskerL (Obj.atom X₁₀) (Word.assoc (Obj.atom X₂) (Obj.atom
    X₃) (Obj.atom X₄))))

/-- a piece of a coherence word (generated) -/
abbrev wq285 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.assoc (Obj.atom X₈) (Obj.atom X₁₀) (Obj.tensor (Obj.tensor (Obj.atom X₂)
    (Obj.atom X₃)) (Obj.atom X₄))) (wq284 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq286 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.assoc (Obj.tensor (Obj.atom X₈) (Obj.atom X₁₀)) (Obj.tensor (Obj.atom X₂)
    (Obj.atom X₃)) (Obj.atom X₄)) (wq285 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq287 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq283 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₁) (Word.whiskerL
    (Obj.atom X₉) (wq286 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq288 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq282 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₇) (wq287 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq289 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq281 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₆) (wq288 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq290 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq280 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq289 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq291 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq277 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq279 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq290 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq292 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₁) (Obj.atom X₉) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₁₀)
    (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq293 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom X₁) (Obj.atom X₉)) (Obj.atom X₈) (Obj.tensor (Obj.atom X₁₀)
    (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev wq294 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom X₇) (Word.comp (wq292 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq293 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq295 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₆) (Obj.atom X₇) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom X₁)
    (Obj.atom X₉)) (Obj.atom X₈)) (Obj.tensor (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₂)
    (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq296 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₆) (wq294 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq295 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq297 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom X₁) (Obj.atom X₉)) (Obj.atom X₈)) (Obj.tensor (Obj.atom X₁₀)
    (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq298 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom X₅) (wq296 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (wq297 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq299 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom X₁) (Obj.atom X₉)) (Obj.atom X₈)) (Obj.tensor
    (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev wq300 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇))) (wq299 X₁ X₂
    X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq301 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.atom X₇)) (Obj.tensor (Obj.tensor
    (Obj.atom X₈) (Obj.tensor (Obj.atom X₁) (Obj.atom X₉))) (Obj.tensor (Obj.atom X₁₀)
    (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq302 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₆) (Obj.atom X₇) (Obj.tensor (Obj.tensor (Obj.atom X₈) (Obj.tensor
    (Obj.atom X₁) (Obj.atom X₉))) (Obj.tensor (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₂)
    (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev wq303 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₈) (Obj.tensor (Obj.atom X₁) (Obj.atom X₉)) (Obj.tensor (Obj.atom X₁₀)
    (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev wq304 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom X₁) (Obj.atom X₉) (Obj.tensor (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₂)
    (Obj.tensor (Obj.atom X₃) (Obj.atom X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev wq305 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq303 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₈) (wq304 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq306 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq302 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₆) (Word.whiskerL
    (Obj.atom X₇) (wq305 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev wq307 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq301 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom X₅) (wq306 X₁ X₂ X₃
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq308 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq298 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq300 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq307 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq309 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (wq258 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq265 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀)) (Word.comp (wq291 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq308 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq310 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq228 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq253 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq309 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq311 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq187 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq204 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq310 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq312 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (wq155 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (wq166 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀) (wq311 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev wq313 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (wq120 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq129 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀)) (wq312 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev wq314 (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (wq101 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq113 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉
    X₁₀)) (wq313 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

end Pieces

section TenStrandWords

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]
variable (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B)

/-- The stacking `X0 = [1, …, 10]` as a tensor word. -/
abbrev tenObjSource : Obj B := (Obj.tensor (Obj.atom X₁) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.tensor (Obj.atom X₄) (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₉) (Obj.atom X₁₀))))))))))

/-- The stacking `S = [5, 6, 7, 8, 1, 9, 10, 2, 3, 4]` as a tensor word. -/
abbrev tenObjTarget : Obj B := (Obj.tensor (Obj.atom X₅) (Obj.tensor (Obj.atom X₆) (Obj.tensor (Obj.atom X₇) (Obj.tensor (Obj.atom X₈) (Obj.tensor (Obj.atom X₁) (Obj.tensor (Obj.atom X₉) (Obj.tensor (Obj.atom X₁₀) (Obj.tensor (Obj.atom X₂) (Obj.tensor (Obj.atom X₃) (Obj.atom X₄))))))))))

/-- `Π_J = ⟦(3 4) ▷ (5 6 7 8)⟧ ⟦(3 4) ▷ (9 10)⟧ ⟦(1 2) ▷ (5 6 7 8)⟧ ⟦2 ▷ (9 10)⟧ : X0 → S` as a coherence word (the node's step 2, part (i): the braidings left by the jumps (J-b), (J-c), (J-d) of `def_3_fold_twisting_gamma1` (5a)). -/
def tenWordJ : Word (tenObjSource X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tenObjTarget X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) :=
(Word.comp (wq24 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (wq92 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- `Π' = ⟦3 ▷ (4 5 6 7)⟧ ⟦4 ▷ (5 6 7)⟧ ⟦8 ▷ 9⟧ ⟦(1 2) ▷ (5 6)⟧ ⟦(7 4) ▷ 3⟧ ⟦(2 3) ▷ 7⟧ ⟦(7 2 3 4) ▷ 9⟧ ⟦4 ▷ (8 10)⟧ ⟦(1 9) ▷ 7⟧ ⟦(2 3) ▷ (8 10)⟧ ⟦(1 9) ▷ 8⟧ : X0 → S` as a coherence word (the node's step 3: `G2⁺`, `G1` of the figure's node `C2` and the eight sink slides (s1)-(s8) of its opening (4)). -/
def tenWordC2 : Word (tenObjSource X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (tenObjTarget X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) :=
(wq314 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)

/-- The stacking `X0` as a 0-cell, right-bracketed. -/
abbrev tenStrandStackSource : B := (tenObjSource X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval

/-- The stacking `S` as a 0-cell, right-bracketed. -/
abbrev tenStrandStackTarget : B := (tenObjTarget X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval

/-- The 1-cell `Π_J : X0 ⟶ S` of the node's step 2 (part (i)): `(tenWordJ …).eval`; each block crossing `⟦Z ▷ W⟧` is
the associators from the right-bracketed stacking to `P ⊗ ((Z ⊗ W) ⊗ T)` (`P`, `T` the strands below and above, `Z`,
`W` right-bracketed), the braiding `b_{Z,W}` whiskered there, and the associators back. -/
abbrev tenStrandWordJ : tenStrandStackSource X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ⟶ tenStrandStackTarget X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ := (tenWordJ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval

/-- The 1-cell `Π' : X0 ⟶ S` of the node's step 3: `(tenWordC2 …).eval`, same convention. -/
abbrev tenStrandWordC2 : tenStrandStackSource X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ⟶ tenStrandStackTarget X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ := (tenWordC2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval

example : tenStrandStackSource X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ =
    X₁ ⊗ (X₂ ⊗ (X₃ ⊗ (X₄ ⊗ (X₅ ⊗ (X₆ ⊗ (X₇ ⊗ (X₈ ⊗ (X₉ ⊗ X₁₀)))))))) := rfl
example : tenStrandStackTarget X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ =
    X₅ ⊗ (X₆ ⊗ (X₇ ⊗ (X₈ ⊗ (X₁ ⊗ (X₉ ⊗ (X₁₀ ⊗ (X₂ ⊗ (X₃ ⊗ X₄)))))))) := rfl

end TenStrandWords

end BraidedMonoidalBicategory

end Cattrace
