import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Penumbras

The structure of a *penumbra* on a bicategory `B` valued in a monoidal category `T`, Definition 5.1
of J. A. Campbell, K. Ponto, *Iterated traces in 2-categories and Lefschetz theorems*
(arXiv:1908.07497; `literature/iterated_traces-src/iterated_traces.tex`, lines 776-797, and its
figure `def:penumbra`, lines 819-865, which the PDF prints as Figure 6.1 on page 17). DAG node
`def_penumbra`.

A penumbra consists of, for every 0-cell `A` of `B`, four functors `B(A, A) → T`,

* `sh` = `⟨−⟩` (tex `\sh`), `dsh` = `⟨⟨−⟩⟩` (tex `\dsh`), `csh` = `⟨⟨−⟩` (tex `\csh`),
  `esh` = `⟨−⟩⟩` (tex `\esh`); the PDF draws them `⟨M⟩`, `⟩M⟨`, `⟨M⟨`, `⟩M⟩`,

six structure maps, each natural in both arguments, written in the paper with the letter `λ` when
they merge two tensor factors into one bracket of a composite and `κ` when they split one bracket
of a composite into two tensor factors, the subscript being the bracket type of the composite,

* `λ_⟩⟨ : ⟨⟨M⟩⟩ ⊗ ⟨⟨N⟩ → ⟨⟨M ⊙ N⟩⟩` (tex `\rspl`), here `lambda_dsh`,
* `κ_⟩⟨ : ⟨⟨M ⊙ N⟩⟩ → ⟨M⟩⟩ ⊗ ⟨⟨N⟩⟩` (tex `\luspl`), here `kappa_dsh`,
* `λ_⟩⟩ : ⟨⟨M⟩⟩ ⊗ ⟨N⟩ → ⟨M ⊙ N⟩⟩` (tex `\uspl`), here `lambda_esh`,
* `κ_⟨⟨ : ⟨⟨M ⊙ N⟩ → ⟨M⟩ ⊗ ⟨⟨N⟩⟩` (tex `\spl`), here `kappa_csh`,
* `λ_⟨⟩ : ⟨⟨M⟩ ⊗ ⟨N⟩ → ⟨M ⊙ N⟩` (tex `\lspl`), here `lambda_sh`,
* `κ_⟨⟩ : ⟨M ⊙ N⟩ → ⟨M⟩ ⊗ ⟨N⟩⟩` (tex `\ruspl`), here `kappa_sh`,

two unit maps

* `ι_⟨⟨ : I → ⟨⟨U_A⟩` (tex `\iunit`), here `iota_csh`, and `ι_⟩⟩ : ⟨U_A⟩⟩ → I` (tex `\ounit`),
  here `iota_esh`,

and the eight commuting squares of the figure `def:penumbra`, (P1)-(P8) in the numbering of the
DAG node (the squares in reading order, row by row). Since `λ` is a keyword of Lean, the three
Greek letters are transliterated as `lambda`, `kappa`, `iota`.

## Translation

The paper's `B(A, A)` is Mathlib's hom-category `A ⟶ A`, its horizontal composite `M ⊙ N` is
`M ≫ N` (Definition 2.9 of the paper fixes this order), `U_A` is `𝟙 A`, and the associator and
unitors of `B` are `α_ M N P : (M ≫ N) ≫ P ≅ M ≫ (N ≫ P)`, `λ_ M : 𝟙 A ≫ M ≅ M`,
`ρ_ M : M ≫ 𝟙 A ≅ M`; a 2-cell `f : M ⟶ M'` composed horizontally with a 1-cell is `f ▷ N` or
`M ◁ f`. In `T`, `I` is `𝟙_ T`, and `α_`, `λ_`, `ρ_`, `◁`, `▷` are Mathlib's associator, unitors
and whiskerings; the paper's `id ⊗ f` is `X ◁ f` and `f ⊗ id` is `f ▷ X`. Composition is written
in diagrammatic order throughout, `f ≫ g` = "`f` then `g`", as the paper's composites read along
the arrows.

The paper suppresses the associators of `B` and of `T` and draws the unitors as unlabeled arrows;
here they are inserted exactly where typing requires them, in the places the DAG node fixes. Since
an associator is an isomorphism, moving it to the other side of an equation gives an equivalent
condition.

In the source below, the bicategory's isomorphisms are written by name, `Bicategory.associator`,
`Bicategory.leftUnitor`, `Bicategory.rightUnitor`: with both `Bicategory` and `MonoidalCategory`
open, the notations `α_`, `λ_`, `ρ_` elaborate on 1-cells only when the isomorphism has an expected
type, which it has not under `.hom`. They print as `α_ M N P`, `λ_ M`, `ρ_ M` all the same.

## Design

* The four functors are plain fields `∀ A : B, (A ⟶ A) ⥤ T`, on the hom-category `A ⟶ A` with
  its category instance from the bicategory, and the composite `M ⊙ N` is written `M ≫ N`.
  Mathlib's monoidal structure on `A ⟶ A` (`CategoryTheory.EndMonoidal`, in
  `Mathlib.CategoryTheory.Bicategory.End`) is not used and not imported: importing it makes `◁`
  and `▷` ambiguous on 2-cells of `B`, between the bicategory's and the monoidal category's, for
  every user of this file. `EndMonoidal A` is an `abbrev` of `A ⟶ A`, so a user who wants it can
  import it and use the fields unchanged.
* The six structure maps are families of morphisms indexed by the 1-cells, and their naturality
  is stated as separate fields, one for each argument, in the form and orientation of Mathlib's
  `Functor.LaxMonoidal.μ_natural_left/right` (for the `λ`'s) and
  `Functor.OplaxMonoidal.δ_natural_left/right` (for the `κ`'s). Naturality in each argument
  separately is equivalent to the paper's naturality in the pair `(M, N)`, since a morphism
  `(f, g)` of `B(A, A) × B(A, A)` is `(f, id) ; (id, g)`. This flat form is what the paper's
  proofs use (they rewrite with one naturality square at a time, in exactly this orientation),
  and it is what a construction of a penumbra (Theorem 6.18) can fill in directly.
* The eight equations are stated with the DAG node's left-hand sides on the left: for (P1), (P2),
  (P5)-(P8) that is the composite of `T`-side maps that the proof of Lemma 5.2 meets and rewrites.
* Nothing is added: no symmetry, no shadow structure, no extra axiom. An umbra (Definition 5.3)
  adds a shadow structure on `sh` and `dsh` and one more square on top of this structure.
-/

universe w v u v' u'

open CategoryTheory Bicategory MonoidalCategory

namespace Cattrace

/-- A **penumbra** on a bicategory `B` valued in a monoidal category `(T, ⊗, I)` (Campbell–Ponto,
Definition 5.1, `iterated_traces.tex` lines 776-797; DAG node `def_penumbra`): for every 0-cell
`A`, four functors `⟨−⟩`, `⟨⟨−⟩⟩`, `⟨⟨−⟩`, `⟨−⟩⟩ : B(A, A) → T` (`sh`, `dsh`, `csh`, `esh`), six
structure maps natural in both arguments (`lambda_dsh`, `kappa_dsh`, `lambda_esh`, `kappa_csh`,
`lambda_sh`, `kappa_sh`), two unit maps (`iota_csh`, `iota_esh`), and the eight commuting squares
of the figure `def:penumbra` (lines 819-865; PDF Figure 6.1), numbered (P1)-(P8) in reading order.

The paper's `M ⊙ N` is `M ≫ N`, `U_A` is `𝟙 A`, and `id ⊗ f`, `f ⊗ id` are `X ◁ f`, `f ▷ X`; see
the module docstring for the full translation. -/
structure Penumbra (B : Type u) [Bicategory.{w, v} B] (T : Type u') [Category.{v'} T]
    [MonoidalCategory T] where
  /-- The functor `⟨−⟩ : B(A, A) → T` (tex `\sh`; drawn `⟨M⟩` in the PDF; `sh` in the DAG node),
  for every 0-cell `A` (Definition 5.1, line 778). -/
  sh : ∀ A : B, (A ⟶ A) ⥤ T
  /-- The functor `⟨⟨−⟩⟩ : B(A, A) → T` (tex `\dsh`; drawn `⟩M⟨` in the PDF; `dsh` in the DAG
  node), for every 0-cell `A` (Definition 5.1, line 778). -/
  dsh : ∀ A : B, (A ⟶ A) ⥤ T
  /-- The functor `⟨⟨−⟩ : B(A, A) → T` (tex `\csh`; drawn `⟨M⟨` in the PDF; `csh` in the DAG
  node), for every 0-cell `A` (Definition 5.1, line 778). -/
  csh : ∀ A : B, (A ⟶ A) ⥤ T
  /-- The functor `⟨−⟩⟩ : B(A, A) → T` (tex `\esh`; drawn `⟩M⟩` in the PDF; `esh` in the DAG
  node), for every 0-cell `A` (Definition 5.1, line 778). -/
  esh : ∀ A : B, (A ⟶ A) ⥤ T
  /-- The structure map `λ_⟩⟨ : ⟨⟨M⟩⟩ ⊗ ⟨⟨N⟩ → ⟨⟨M ⊙ N⟩⟩` (tex `\rspl`; `λ_dsh` in the DAG node),
  Definition 5.1, line 782. -/
  lambda_dsh : ∀ {A : B} (M N : A ⟶ A), (dsh A).obj M ⊗ (csh A).obj N ⟶ (dsh A).obj (M ≫ N)
  /-- The structure map `κ_⟩⟨ : ⟨⟨M ⊙ N⟩⟩ → ⟨M⟩⟩ ⊗ ⟨⟨N⟩⟩` (tex `\luspl`; `κ_dsh` in the DAG node),
  Definition 5.1, line 784. -/
  kappa_dsh : ∀ {A : B} (M N : A ⟶ A), (dsh A).obj (M ≫ N) ⟶ (esh A).obj M ⊗ (dsh A).obj N
  /-- The structure map `λ_⟩⟩ : ⟨⟨M⟩⟩ ⊗ ⟨N⟩ → ⟨M ⊙ N⟩⟩` (tex `\uspl`; `λ_esh` in the DAG node),
  Definition 5.1, line 786. -/
  lambda_esh : ∀ {A : B} (M N : A ⟶ A), (dsh A).obj M ⊗ (sh A).obj N ⟶ (esh A).obj (M ≫ N)
  /-- The structure map `κ_⟨⟨ : ⟨⟨M ⊙ N⟩ → ⟨M⟩ ⊗ ⟨⟨N⟩⟩` (tex `\spl`; `κ_csh` in the DAG node),
  Definition 5.1, line 787. -/
  kappa_csh : ∀ {A : B} (M N : A ⟶ A), (csh A).obj (M ≫ N) ⟶ (sh A).obj M ⊗ (dsh A).obj N
  /-- The structure map `λ_⟨⟩ : ⟨⟨M⟩ ⊗ ⟨N⟩ → ⟨M ⊙ N⟩` (tex `\lspl`; `λ_sh` in the DAG node),
  Definition 5.1, line 789. -/
  lambda_sh : ∀ {A : B} (M N : A ⟶ A), (csh A).obj M ⊗ (sh A).obj N ⟶ (sh A).obj (M ≫ N)
  /-- The structure map `κ_⟨⟩ : ⟨M ⊙ N⟩ → ⟨M⟩ ⊗ ⟨N⟩⟩` (tex `\ruspl`; `κ_sh` in the DAG node),
  Definition 5.1, line 791. -/
  kappa_sh : ∀ {A : B} (M N : A ⟶ A), (sh A).obj (M ≫ N) ⟶ (sh A).obj M ⊗ (esh A).obj N
  /-- Naturality of `λ_⟩⟨` (`lambda_dsh`) in its first argument (Definition 5.1, line 780,
  "natural maps"): for a 2-cell `f : M ⟶ M'`, `(⟨⟨f⟩⟩ ⊗ id) ; λ_⟩⟨ = λ_⟩⟨ ; ⟨⟨f ⊙ id⟩⟩`. -/
  lambda_dsh_natural_left : ∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
    (dsh A).map f ▷ (csh A).obj N ≫ lambda_dsh M' N = lambda_dsh M N ≫ (dsh A).map (f ▷ N)
  /-- Naturality of `λ_⟩⟨` (`lambda_dsh`) in its second argument (Definition 5.1, line 780): for a
  2-cell `g : N ⟶ N'`, `(id ⊗ ⟨⟨g⟩) ; λ_⟩⟨ = λ_⟩⟨ ; ⟨⟨id ⊙ g⟩⟩`. -/
  lambda_dsh_natural_right : ∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
    (dsh A).obj M ◁ (csh A).map g ≫ lambda_dsh M N' = lambda_dsh M N ≫ (dsh A).map (M ◁ g)
  /-- Naturality of `κ_⟩⟨` (`kappa_dsh`) in its first argument (Definition 5.1, line 780): for a
  2-cell `f : M ⟶ M'`, `κ_⟩⟨ ; (⟨f⟩⟩ ⊗ id) = ⟨⟨f ⊙ id⟩⟩ ; κ_⟩⟨`. -/
  kappa_dsh_natural_left : ∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
    kappa_dsh M N ≫ (esh A).map f ▷ (dsh A).obj N = (dsh A).map (f ▷ N) ≫ kappa_dsh M' N
  /-- Naturality of `κ_⟩⟨` (`kappa_dsh`) in its second argument (Definition 5.1, line 780): for a
  2-cell `g : N ⟶ N'`, `κ_⟩⟨ ; (id ⊗ ⟨⟨g⟩⟩) = ⟨⟨id ⊙ g⟩⟩ ; κ_⟩⟨`. -/
  kappa_dsh_natural_right : ∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
    kappa_dsh M N ≫ (esh A).obj M ◁ (dsh A).map g = (dsh A).map (M ◁ g) ≫ kappa_dsh M N'
  /-- Naturality of `λ_⟩⟩` (`lambda_esh`) in its first argument (Definition 5.1, line 780): for a
  2-cell `f : M ⟶ M'`, `(⟨⟨f⟩⟩ ⊗ id) ; λ_⟩⟩ = λ_⟩⟩ ; ⟨f ⊙ id⟩⟩`. -/
  lambda_esh_natural_left : ∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
    (dsh A).map f ▷ (sh A).obj N ≫ lambda_esh M' N = lambda_esh M N ≫ (esh A).map (f ▷ N)
  /-- Naturality of `λ_⟩⟩` (`lambda_esh`) in its second argument (Definition 5.1, line 780): for a
  2-cell `g : N ⟶ N'`, `(id ⊗ ⟨g⟩) ; λ_⟩⟩ = λ_⟩⟩ ; ⟨id ⊙ g⟩⟩`. -/
  lambda_esh_natural_right : ∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
    (dsh A).obj M ◁ (sh A).map g ≫ lambda_esh M N' = lambda_esh M N ≫ (esh A).map (M ◁ g)
  /-- Naturality of `κ_⟨⟨` (`kappa_csh`) in its first argument (Definition 5.1, line 780): for a
  2-cell `f : M ⟶ M'`, `κ_⟨⟨ ; (⟨f⟩ ⊗ id) = ⟨⟨f ⊙ id⟩ ; κ_⟨⟨`. -/
  kappa_csh_natural_left : ∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
    kappa_csh M N ≫ (sh A).map f ▷ (dsh A).obj N = (csh A).map (f ▷ N) ≫ kappa_csh M' N
  /-- Naturality of `κ_⟨⟨` (`kappa_csh`) in its second argument (Definition 5.1, line 780): for a
  2-cell `g : N ⟶ N'`, `κ_⟨⟨ ; (id ⊗ ⟨⟨g⟩⟩) = ⟨⟨id ⊙ g⟩ ; κ_⟨⟨`. -/
  kappa_csh_natural_right : ∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
    kappa_csh M N ≫ (sh A).obj M ◁ (dsh A).map g = (csh A).map (M ◁ g) ≫ kappa_csh M N'
  /-- Naturality of `λ_⟨⟩` (`lambda_sh`) in its first argument (Definition 5.1, line 780): for a
  2-cell `f : M ⟶ M'`, `(⟨⟨f⟩ ⊗ id) ; λ_⟨⟩ = λ_⟨⟩ ; ⟨f ⊙ id⟩`. -/
  lambda_sh_natural_left : ∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
    (csh A).map f ▷ (sh A).obj N ≫ lambda_sh M' N = lambda_sh M N ≫ (sh A).map (f ▷ N)
  /-- Naturality of `λ_⟨⟩` (`lambda_sh`) in its second argument (Definition 5.1, line 780): for a
  2-cell `g : N ⟶ N'`, `(id ⊗ ⟨g⟩) ; λ_⟨⟩ = λ_⟨⟩ ; ⟨id ⊙ g⟩`. -/
  lambda_sh_natural_right : ∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
    (csh A).obj M ◁ (sh A).map g ≫ lambda_sh M N' = lambda_sh M N ≫ (sh A).map (M ◁ g)
  /-- Naturality of `κ_⟨⟩` (`kappa_sh`) in its first argument (Definition 5.1, line 780): for a
  2-cell `f : M ⟶ M'`, `κ_⟨⟩ ; (⟨f⟩ ⊗ id) = ⟨f ⊙ id⟩ ; κ_⟨⟩`. -/
  kappa_sh_natural_left : ∀ {A : B} {M M' : A ⟶ A} (f : M ⟶ M') (N : A ⟶ A),
    kappa_sh M N ≫ (sh A).map f ▷ (esh A).obj N = (sh A).map (f ▷ N) ≫ kappa_sh M' N
  /-- Naturality of `κ_⟨⟩` (`kappa_sh`) in its second argument (Definition 5.1, line 780): for a
  2-cell `g : N ⟶ N'`, `κ_⟨⟩ ; (id ⊗ ⟨g⟩⟩) = ⟨id ⊙ g⟩ ; κ_⟨⟩`. -/
  kappa_sh_natural_right : ∀ {A : B} (M : A ⟶ A) {N N' : A ⟶ A} (g : N ⟶ N'),
    kappa_sh M N ≫ (sh A).obj M ◁ (esh A).map g = (sh A).map (M ◁ g) ≫ kappa_sh M N'
  /-- The unit map `ι_⟨⟨ : I → ⟨⟨U_A⟩` (tex `\iunit`; `ι_csh` in the DAG node), Definition 5.1,
  line 794. -/
  iota_csh : ∀ A : B, 𝟙_ T ⟶ (csh A).obj (𝟙 A)
  /-- The unit map `ι_⟩⟩ : ⟨U_A⟩⟩ → I` (tex `\ounit`; `ι_esh` in the DAG node), Definition 5.1,
  line 794. -/
  iota_esh : ∀ A : B, (esh A).obj (𝟙 A) ⟶ 𝟙_ T
  /-- (P1), the first square of the figure `def:penumbra` (top left, lines 820-826): both ways
  around `⟨⟨M ⊙ N⟩ ⊗ ⟨P⟩ → ⟨M⟩ ⊗ ⟨N ⊙ P⟩⟩` agree,
  `(κ_⟨⟨ ⊗ id) ; a_T ; (id ⊗ λ_⟩⟩) = λ_⟨⟩ ; ⟨a_B⟩ ; κ_⟨⟩`, with `κ_⟨⟨` at `(M, N)`, `λ_⟩⟩` at
  `(N, P)`, `λ_⟨⟩` at `(M ⊙ N, P)` and `κ_⟨⟩` at `(M, N ⊙ P)`. -/
  associativity_sh : ∀ {A : B} (M N P : A ⟶ A),
    kappa_csh M N ▷ (sh A).obj P ≫ (α_ ((sh A).obj M) ((dsh A).obj N) ((sh A).obj P)).hom ≫
        (sh A).obj M ◁ lambda_esh N P =
      lambda_sh (M ≫ N) P ≫ (sh A).map (Bicategory.associator M N P).hom ≫ kappa_sh M (N ≫ P)
  /-- (P2), the second square of the figure `def:penumbra` (top right, lines 827-832): both ways
  around `⟨⟨M⟩⟩ ⊗ ⟨⟨N ⊙ P⟩ → ⟨M ⊙ N⟩⟩ ⊗ ⟨⟨P⟩⟩` agree,
  `(id ⊗ κ_⟨⟨) ; a_T⁻¹ ; (λ_⟩⟩ ⊗ id) = λ_⟩⟨ ; ⟨⟨a_B⁻¹⟩⟩ ; κ_⟩⟨`, with `κ_⟨⟨` at `(N, P)`, `λ_⟩⟩`
  at `(M, N)`, `λ_⟩⟨` at `(M, N ⊙ P)` and `κ_⟩⟨` at `(M ⊙ N, P)`. -/
  associativity_dsh : ∀ {A : B} (M N P : A ⟶ A),
    (dsh A).obj M ◁ kappa_csh N P ≫ (α_ ((dsh A).obj M) ((sh A).obj N) ((dsh A).obj P)).inv ≫
        lambda_esh M N ▷ (dsh A).obj P =
      lambda_dsh M (N ≫ P) ≫ (dsh A).map (Bicategory.associator M N P).inv ≫ kappa_dsh (M ≫ N) P
  /-- (P3), the third square of the figure `def:penumbra` (second row left, lines 834-839): both
  ways around `⟨⟨(M ⊙ N) ⊙ P⟩ → ⟨M⟩ ⊗ (⟨N⟩⟩ ⊗ ⟨⟨P⟩⟩)` agree,
  `⟨⟨a_B⟩ ; κ_⟨⟨ ; (id ⊗ κ_⟩⟨) = κ_⟨⟨ ; (κ_⟨⟩ ⊗ id) ; a_T`, with the first `κ_⟨⟨` at `(M, N ⊙ P)`,
  the second at `(M ⊙ N, P)`, `κ_⟩⟨` at `(N, P)` and `κ_⟨⟩` at `(M, N)`. -/
  associativity_csh : ∀ {A : B} (M N P : A ⟶ A),
    (csh A).map (Bicategory.associator M N P).hom ≫ kappa_csh M (N ≫ P) ≫
        (sh A).obj M ◁ kappa_dsh N P =
      kappa_csh (M ≫ N) P ≫ kappa_sh M N ▷ (dsh A).obj P ≫
        (α_ ((sh A).obj M) ((esh A).obj N) ((dsh A).obj P)).hom
  /-- (P4), the fourth square of the figure `def:penumbra` (second row right, lines 841-846): both
  ways around `(⟨⟨P⟩⟩ ⊗ ⟨⟨N⟩) ⊗ ⟨M⟩ → ⟨(P ⊙ N) ⊙ M⟩⟩` agree,
  `(λ_⟩⟨ ⊗ id) ; λ_⟩⟩ = a_T ; (id ⊗ λ_⟨⟩) ; λ_⟩⟩ ; ⟨a_B⁻¹⟩⟩`, with `λ_⟩⟨` at `(P, N)`, the first
  `λ_⟩⟩` at `(P ⊙ N, M)`, `λ_⟨⟩` at `(N, M)` and the second `λ_⟩⟩` at `(P, N ⊙ M)`. The 1-cells
  are named `P N M` as in the figure, in the order in which they appear in the source object. -/
  associativity_esh : ∀ {A : B} (P N M : A ⟶ A),
    lambda_dsh P N ▷ (sh A).obj M ≫ lambda_esh (P ≫ N) M =
      (α_ ((dsh A).obj P) ((csh A).obj N) ((sh A).obj M)).hom ≫ (dsh A).obj P ◁ lambda_sh N M ≫
        lambda_esh P (N ≫ M) ≫ (esh A).map (Bicategory.associator P N M).inv
  /-- (P5), the fifth square of the figure `def:penumbra` (third row left, lines 848-851): both
  ways around `I ⊗ ⟨M⟩ → ⟨M⟩` agree, `(ι_⟨⟨ ⊗ id) ; λ_⟨⟩ ; ⟨l_B⟩ = l_T`, with `λ_⟨⟩` at
  `(U_A, M)`; the unlabeled arrows of the figure are the unit isomorphisms
  `⟨l_B⟩ : ⟨U_A ⊙ M⟩ → ⟨M⟩` and `l_T : I ⊗ ⟨M⟩ → ⟨M⟩`. -/
  left_unitality_sh : ∀ {A : B} (M : A ⟶ A),
    iota_csh A ▷ (sh A).obj M ≫ lambda_sh (𝟙 A) M ≫ (sh A).map (Bicategory.leftUnitor M).hom =
      (λ_ ((sh A).obj M)).hom
  /-- (P6), the sixth square of the figure `def:penumbra` (third row right, lines 852-855): both
  ways around `⟨⟨M⟩⟩ ⊗ I → ⟨⟨M⟩⟩` agree, `(id ⊗ ι_⟨⟨) ; λ_⟩⟨ ; ⟨⟨r_B⟩⟩ = r_T`, with `λ_⟩⟨` at
  `(M, U_A)`; the unlabeled arrows are `⟨⟨r_B⟩⟩ : ⟨⟨M ⊙ U_A⟩⟩ → ⟨⟨M⟩⟩` and
  `r_T : ⟨⟨M⟩⟩ ⊗ I → ⟨⟨M⟩⟩`. -/
  right_unitality_dsh : ∀ {A : B} (M : A ⟶ A),
    (dsh A).obj M ◁ iota_csh A ≫ lambda_dsh M (𝟙 A) ≫ (dsh A).map (Bicategory.rightUnitor M).hom =
      (ρ_ ((dsh A).obj M)).hom
  /-- (P7), the seventh square of the figure `def:penumbra` (fourth row left, lines 857-860): both
  ways around `⟨M ⊙ U_A⟩ → ⟨M⟩` agree, `κ_⟨⟩ ; (id ⊗ ι_⟩⟩) ; r_T = ⟨r_B⟩`, with `κ_⟨⟩` at
  `(M, U_A)`; the unlabeled arrows are `r_T : ⟨M⟩ ⊗ I → ⟨M⟩` and `⟨r_B⟩ : ⟨M ⊙ U_A⟩ → ⟨M⟩`. (The
  figure writes the object `⟨M⟩ ⊗ I` as `⟨M⟩ ⊙ I`, a typo: it is an object of `T`.) -/
  right_unitality_sh : ∀ {A : B} (M : A ⟶ A),
    kappa_sh M (𝟙 A) ≫ (sh A).obj M ◁ iota_esh A ≫ (ρ_ ((sh A).obj M)).hom =
      (sh A).map (Bicategory.rightUnitor M).hom
  /-- (P8), the eighth square of the figure `def:penumbra` (fourth row right, lines 861-864): both
  ways around `⟨⟨U_A ⊙ M⟩⟩ → ⟨⟨M⟩⟩` agree, `κ_⟩⟨ ; (ι_⟩⟩ ⊗ id) ; l_T = ⟨⟨l_B⟩⟩`, with `κ_⟩⟨` at
  `(U_A, M)`; the unlabeled arrows are `l_T : I ⊗ ⟨⟨M⟩⟩ → ⟨⟨M⟩⟩` and
  `⟨⟨l_B⟩⟩ : ⟨⟨U_A ⊙ M⟩⟩ → ⟨⟨M⟩⟩`. (The figure writes the object `I ⊗ ⟨⟨M⟩⟩` as `I ⊙ ⟨⟨M⟩⟩`, a
  typo: it is an object of `T`.) -/
  left_unitality_dsh : ∀ {A : B} (M : A ⟶ A),
    kappa_dsh (𝟙 A) M ≫ iota_esh A ▷ (dsh A).obj M ≫ (λ_ ((dsh A).obj M)).hom =
      (dsh A).map (Bicategory.leftUnitor M).hom

namespace Penumbra

attribute [reassoc (attr := simp)] lambda_dsh_natural_left lambda_dsh_natural_right
  kappa_dsh_natural_left kappa_dsh_natural_right lambda_esh_natural_left lambda_esh_natural_right
  kappa_csh_natural_left kappa_csh_natural_right lambda_sh_natural_left lambda_sh_natural_right
  kappa_sh_natural_left kappa_sh_natural_right

attribute [reassoc] associativity_sh associativity_dsh associativity_csh associativity_esh
  left_unitality_sh right_unitality_dsh right_unitality_sh left_unitality_dsh

end Penumbra

end Cattrace
