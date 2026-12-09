import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TenStrandE3
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.SixStrand
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.G1IsCastParts
import Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.TransportCast

/-!
# The braid-coherence cells `Ξ`, `Ξ'` of the 3-fold twisting map

DAG node `lem_3_fold_braid_compat` (main module of the set `ThreeFoldBraidCompat.*`, see
`Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat.Words` for the words, the layer, the one `sorry` theorem
`threeFoldBraid_quasistrictBookkeeping` and the generator). Campbell–Ponto, *Iterated traces in 2-categories and
Lefschetz theorems*: the arrows `γ` of Figures 7.1 and 7.2, which the paper does not define; the rearrangements
`γ_1`, `γ_2` of `def_3_fold_twisting_gamma1`, `_gamma2` take their braid-coherence content from the cells here.

* `tenStrandBraidCompat X₁ … X₁₀ : tenStrandWordJ … ≅ tenStrandWordC2 …`: the node's `Ξ : Π_J ⇒ Π'` (part (i),
  steps 4-8), the inverse of the chain `tenStrandBraidCompatInv = A ≪≫ B ≪≫ C ≪≫ D1 ≪≫ D2 ≪≫ E1 ≪≫ E2 ≪≫ E3` of the eight
  part modules; it uses the hexagon modifications `R`, `S`, the pseudonaturality of `b` at two braidings, the
  interchanger, and the syllepsis exactly four times (`ν_{A,A*}` at `(mA, c1A*)`, `ν_{A,A}` at `(e8A, mA)`,
  `ν_{A,A*}` at `(e8A, ebA*)`, `ν_{A*,A*}` at `(ccA*, ebA*)`).
* `sixStrandBraidCompat X₅ … X₁₀ : sixStrandWordJ … ≅ sixStrandWordC4 …`: the node's `Ξ'` (part (ii), step 10;
  `…ThreeFoldBraidCompat.SixStrand`), with the syllepsis exactly twice.
* `exists_isIso_tenStrandBraidCompat`, `exists_isIso_sixStrandBraidCompat`: the node's literal claims.
* The naturality statements of the node's step 9, one per slot of the γ nodes' families: `Ξ` natural in the
  1-cell on `X₅ = ccA` (`tenStrandBraidCompat_natural`, the family `ρ_Z` of `def_3_fold_twisting_gamma1`), on `X₃ = mA`
  (`tenStrandBraidCompat_natural₃`, the family `ρ'_Z`) and on `X₇ = pA` (`tenStrandBraidCompat_natural₇`); `Ξ'` natural
  in the 1-cell on `X₅` (`sixStrandBraidCompat_natural`) and on `X₇` (`sixStrandBraidCompat_natural₇`, the family `σ_Z`
  of `def_3_fold_twisting_gamma2`). Each is stated through the templates of the words with that strand as the hole
  (`tenTemplateJ`, `tenTemplateJ₃`, …, with `…_eq_fill… := rfl`) and the pseudonaturality `Word.transport` of a word in
  the 1-cell on its hole (the Syntax module): the cell commutes with the transports through the two words. Proved, under
  the quasistrict ruling of 2026-10-30, as equalities of parallel casts (`IsCast.ext`): `Ξ`, `Ξ'` are casts
  (`ThreeFoldBraidCompat.G1IsCastParts`) and so are the transports of one-hole templates (`Word.transport_isCast`,
  `ThreeFoldBraidCompat.TransportCast`).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Assembly

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]
variable (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B)

/-- The chain `Ξ⁻¹ : Π' ≅ Π_J` of the node's steps 4-8, the eight parts composed. -/
noncomputable def tenStrandBraidCompatInv : tenStrandWordC2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≅ tenStrandWordJ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ :=
  tenStrandBraidCompatA X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatB X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatC X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫
    tenStrandBraidCompatD1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatD2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatE1 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫
    tenStrandBraidCompatE2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatE3 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀

/-- DAG node `lem_3_fold_braid_compat`, part (i): the invertible 2-cell `Ξ : Π_J ⇒ Π'` between the two coherence words
of the ten strands of `def_3_fold_twisting_gamma1` (`tenStrandWordJ`, `tenStrandWordC2`), `tenStrandBraidCompatInv.symm`. -/
noncomputable def tenStrandBraidCompat : tenStrandWordJ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≅ tenStrandWordC2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ :=
  (tenStrandBraidCompatInv X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).symm

/-- The node's literal claim for part (i): an invertible 2-cell `Π_J ⇒ Π'`. -/
theorem exists_isIso_tenStrandBraidCompat :
    ∃ Ξ : tenStrandWordJ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ⟶ tenStrandWordC2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀, IsIso Ξ :=
  ⟨(tenStrandBraidCompat X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).hom, inferInstance⟩

/-- The node's literal claim for part (ii): an invertible 2-cell `Π'_J ⇒ Π4'`. -/
theorem exists_isIso_sixStrandBraidCompat :
    ∃ Ξ' : sixStrandWordJ X₅ X₆ X₇ X₈ X₉ X₁₀ ⟶ sixStrandWordC4 X₅ X₆ X₇ X₈ X₉ X₁₀, IsIso Ξ' :=
  ⟨(sixStrandBraidCompat X₅ X₆ X₇ X₈ X₉ X₁₀).hom, inferInstance⟩

end Assembly

/-! ### Naturality in the 1-cells carried by the strands (the node's step 9)

The templates of the words (over `Option B`, the hole `none` at one strand) are generated with their pieces; the
naturality statements follow each pair of templates. -/

section Naturality

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStruct B]

section Pieces

variable {B : Type u} [Bicategory.{w, v} B]

/-- a piece of a coherence word (generated) -/
abbrev tp0 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tp1 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₇))) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tp2 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.atom (some X₇)))) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tp3 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇))) (Obj.atom (none : Option B))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tp4 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tp5 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tp0 X₆ X₇ X₈ X₉ X₁₀)) (tp1 X₆
    X₇ X₈ X₉ X₁₀)) (Word.comp (tp2 X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tp3 X₆ X₇ X₈ X₉ X₁₀) (tp4 X₆ X₇
    X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp6 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp7 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₈))) (Obj.atom (some
    X₉)) (Obj.atom (some X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tp8 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₆)) (Word.whiskerL (Obj.atom (some X₇)) (Word.comp (tp6 X₆ X₇ X₈
    X₉ X₁₀) (tp7 X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp9 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₈))) (Obj.atom (some X₉))) (Obj.atom (some
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp10 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₈)))
    (Obj.atom (some X₉))) (Obj.atom (some X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tp11 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₈)))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp12 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₈)))
    (Obj.atom (some X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tp13 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₉)) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp14 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₆)) (Word.whiskerL (Obj.atom (some X₇)) (Word.comp (tp12 X₆ X₇
    X₈ X₉ X₁₀) (tp13 X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp15 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇))) (tp10 X₆ X₇ X₈
    X₉ X₁₀)) (Word.comp (tp11 X₆ X₇ X₈ X₉ X₁₀) (tp14 X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tp16 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tp5 X₆ X₇ X₈ X₉ X₁₀) (Word.comp (Word.comp (tp8 X₆ X₇ X₈ X₉ X₁₀) (tp9 X₆ X₇ X₈ X₉
    X₁₀)) (tp15 X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tp17 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (none : Option
    B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tp18 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.atom (some X₆)) (Obj.atom (some X₇))) (Obj.tensor (Obj.atom
    (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tp19 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tp20 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.assocInv (Obj.atom (some X₈)) (Obj.atom (some
    X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp21 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp22 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₇)) (Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tp20 X₆ X₇
    X₈ X₉ X₁₀)) (tp21 X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tp23 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option
    B))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp24 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none
    : Option B)))) (Word.whiskerR (Word.braid (Obj.atom (some X₈)) (Obj.atom (some X₉)))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp25 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option B)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp26 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp27 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.assoc (Obj.atom (some X₉)) (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp28 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₇)) (Word.comp (tp26 X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom
    (some X₆)) (tp27 X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp29 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tp22 X₆ X₇ X₈ X₉ X₁₀) (tp23 X₆ X₇ X₈ X₉ X₁₀)) (Word.comp (tp24 X₆ X₇ X₈
    X₉ X₁₀) (Word.comp (tp25 X₆ X₇ X₈ X₉ X₁₀) (tp28 X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp30 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tp31 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option B))) (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp32 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option B)))
    (Obj.atom (some X₉))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp33 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option B)))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp34 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp35 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₇)) (Word.comp (tp33 X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom
    (some X₉)) (tp34 X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp36 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (Word.comp (tp30 X₆ X₇ X₈ X₉ X₁₀) (tp31 X₆ X₇ X₈
    X₉ X₁₀))) (Word.comp (Word.whiskerL (Obj.atom (some X₇)) (tp32 X₆ X₇ X₈ X₉ X₁₀)) (tp35 X₆ X₇
    X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tp37 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tp38 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₉))) (Obj.atom (some X₆))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tp39 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₉))) (Obj.atom
    (some X₆))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tp40 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tp41 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tp42 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tp39 X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tp40 X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom
    (some X₆)) (tp41 X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tp43 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tp36 X₆ X₇ X₈ X₉ X₁₀) (Word.comp (Word.comp (tp37 X₆ X₇ X₈ X₉ X₁₀) (tp38 X₆ X₇ X₈ X₉
    X₁₀)) (tp42 X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tp44 (X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tp17 X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tp18 X₆ X₇ X₈ X₉ X₁₀) (tp19 X₆ X₇ X₈ X₉
    X₁₀))) (Word.comp (tp29 X₆ X₇ X₈ X₉ X₁₀) (tp43 X₆ X₇ X₈ X₉ X₁₀)))

end Pieces

section Hole₅Six
variable (X₆ X₇ X₈ X₉ X₁₀ : B)

/-- The template of `Π'_J` with the strand `X₅ = ccA`, the slot of the family `ρ_Z` of `def_3_fold_twisting_gamma1` (the segment of `ccA` before `P`, the left pentagon residue `lem_compare_3_shadows_rearrangement_compat`) and of `σ_Z` of `def_3_fold_twisting_gamma2` (the segment of `ccA` between `E_d`'s insertion point and `M`) as the hole: `(sixTemplateJ …).fill X₅ = sixWordJ …` by `rfl`. -/
def sixTemplateJ (X₆ X₇ X₈ X₉ X₁₀ : B) : Word ((Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))) ((Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))) :=
(tp16 X₆ X₇ X₈ X₉ X₁₀)

/-- The template of `Π4'` with the strand `X₅` as the hole. -/
def sixTemplateC4 (X₆ X₇ X₈ X₉ X₁₀ : B) : Word ((Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))) ((Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))) :=
(Word.comp (tp5 X₆ X₇ X₈ X₉ X₁₀) (tp44 X₆ X₇ X₈ X₉ X₁₀))

/-- `sixWordJ` is the filling of its template with the hole at X₅. -/
theorem sixWordJ_eq_fill (X₅ : B) : sixWordJ X₅ X₆ X₇ X₈ X₉ X₁₀ = (sixTemplateJ X₆ X₇ X₈ X₉ X₁₀).fill X₅ := rfl

/-- `sixWordC4` is the filling of its template with the hole at X₅. -/
theorem sixWordC4_eq_fill (X₅ : B) : sixWordC4 X₅ X₆ X₇ X₈ X₉ X₁₀ = (sixTemplateC4 X₆ X₇ X₈ X₉ X₁₀).fill X₅ := rfl

/-- **`Ξ'` is natural in the 1-cell on the strand X₅** (the node's step 9, part (ii); the slot: `X₅ = ccA`, the slot of the family `ρ_Z` of `def_3_fold_twisting_gamma1` (the segment of `ccA` before `P`, the left pentagon residue `lem_compare_3_shadows_rearrangement_compat`) and of `σ_Z` of `def_3_fold_twisting_gamma2` (the segment of `ccA` between `E_d`'s insertion point and `M`)): for
`f : X₅ ⟶ X₅'`, placing `f` on the strand before the cell at `X₅'` and transporting it through `Π4'` (`Word.transport`)
equals transporting it through `Π'_J` and placing it after the cell at `X₅`. Proof (step 9, under the quasistrict ruling of 2026-10-30: every structure 2-cell is a cast): both sides of
the square are casts, and two parallel casts are equal (`IsCast.ext`). `Ξ'` at `X₅` and at `X₅'` are casts (`tsn_isCast_sixStrandBraidCompat`, module `ThreeFoldBraidCompat.G1IsCastParts`):
every cell of the chain is a cast — `rebr` by `rebr_isCast`, the hexagon variants `hexRVar₁`, `hexSVar₁` by
`isCast_hexRVar₁`, `isCast_hexSVar₁`, the syllepsis by `isCast_syllepsis`, the pseudonaturality of `b` at an identity on one
side by QS.2 (`isCast_braidNat_id_fst/snd`), the interchange of two block words by `isCast_blockInterchange_eval`, the
associators and unitors of `B` by strictness — and casts are closed under `≪≫`, `.symm`, whiskering and `⊗` on 2-cells
(`tlIso`, `trIso`). The two transports of the one-hole templates are casts (`Word.transport_isCast`, module
`ThreeFoldBraidCompat.TransportCast`), so each side is a composite of a whiskered cast and a cast (`IsCast.comp`,
`IsCast.whiskerLeft`, `IsCast.whiskerRight`). No modification axiom of `R`, `S`, `ν` and no compositor axiom of `b` is used. -/
theorem sixStrandBraidCompat_natural {X₅ X₅' : B} (f : X₅ ⟶ X₅') :
    ((Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))).hom f ◁ (sixStrandBraidCompat X₅' X₆ X₇ X₈ X₉ X₁₀).hom ≫ ((sixTemplateC4 X₆ X₇ X₈ X₉ X₁₀).transport f).hom =
      ((sixTemplateJ X₆ X₇ X₈ X₉ X₁₀).transport f).hom ≫ (sixStrandBraidCompat X₅ X₆ X₇ X₈ X₉ X₁₀).hom ▷ ((Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))).hom f := by
  exact IsCast.ext
    (IsCast.comp (IsCast.whiskerLeft _ (tsn_isCast_sixStrandBraidCompat X₅' X₆ X₇ X₈ X₉ X₁₀))
      (Word.transport_isCast f (sixTemplateC4 X₆ X₇ X₈ X₉ X₁₀)))
    (IsCast.comp (Word.transport_isCast f (sixTemplateJ X₆ X₇ X₈ X₉ X₁₀))
      (IsCast.whiskerRight (tsn_isCast_sixStrandBraidCompat X₅ X₆ X₇ X₈ X₉ X₁₀) _))

end Hole₅Six

section Pieces

variable {B : Type u} [Bicategory.{w, v} B]

/-- a piece of a coherence word (generated) -/
abbrev tr0 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some
    X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tr1 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option
    B))) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tr2 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none
    : Option B)))) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom
    (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tr3 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option B))) (Obj.atom (some X₅))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tr4 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₅))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tr5 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tr0 X₅ X₆ X₈ X₉ X₁₀)) (tr1 X₅ X₆ X₈
    X₉ X₁₀)) (Word.comp (tr2 X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tr3 X₅ X₆ X₈ X₉ X₁₀) (tr4 X₅ X₆ X₈ X₉
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr6 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr7 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₅)) (Obj.atom (some X₈))) (Obj.atom (some X₉))
    (Obj.atom (some X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tr8 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₆)) (Word.whiskerL (Obj.atom (none : Option B)) (Word.comp (tr6
    X₅ X₆ X₈ X₉ X₁₀) (tr7 X₅ X₆ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr9 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom (some X₅)) (Obj.atom (some X₈))) (Obj.atom (some X₉))) (Obj.atom (some
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr10 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₅)) (Obj.atom (some X₈))) (Obj.atom
    (some X₉))) (Obj.atom (some X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tr11 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.tensor (Obj.atom
    (some X₉)) (Obj.tensor (Obj.atom (some X₅)) (Obj.atom (some X₈)))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr12 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₉)) (Word.assoc (Obj.atom (some X₅)) (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr13 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.assoc (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₅)) (Obj.atom (some
    X₈))) (Obj.atom (some X₁₀))) (tr12 X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tr14 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tr11 X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (Word.whiskerL (Obj.atom
    (none : Option B)) (tr13 X₅ X₆ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr15 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option B))) (tr10
    X₅ X₆ X₈ X₉ X₁₀)) (tr14 X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tr16 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tr5 X₅ X₆ X₈ X₉ X₁₀) (Word.comp (Word.comp (tr8 X₅ X₆ X₈ X₉ X₁₀) (tr9 X₅ X₆ X₈ X₉
    X₁₀)) (tr15 X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tr17 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tr18 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.atom (some X₆)) (Obj.atom (none : Option B))) (Obj.tensor
    (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tr19 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₅))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tr20 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₅)) (Word.assocInv (Obj.atom (some X₈)) (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr21 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₅)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr22 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tr20
    X₅ X₆ X₈ X₉ X₁₀)) (tr21 X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tr23 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₅))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr24 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.atom (some X₅)))) (Word.whiskerR (Word.braid (Obj.atom (some X₈)) (Obj.atom (some X₉)))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr25 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₅)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr26 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₅)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr27 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₅)) (Word.assoc (Obj.atom (some X₉)) (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr28 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.comp (tr26 X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL
    (Obj.atom (some X₆)) (tr27 X₅ X₆ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr29 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tr22 X₅ X₆ X₈ X₉ X₁₀) (tr23 X₅ X₆ X₈ X₉ X₁₀)) (Word.comp (tr24 X₅ X₆ X₈
    X₉ X₁₀) (Word.comp (tr25 X₅ X₆ X₈ X₉ X₁₀) (tr28 X₅ X₆ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr30 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tr31 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₅))) (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr32 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₅))) (Obj.atom
    (some X₉))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr33 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₅)))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr34 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₉)) (Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₅))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tr35 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tr32 X₅ X₆ X₈ X₉ X₁₀)) (Word.whiskerL
    (Obj.atom (none : Option B)) (Word.comp (tr33 X₅ X₆ X₈ X₉ X₁₀) (tr34 X₅ X₆ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr36 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (Word.comp (tr30 X₅ X₆ X₈ X₉ X₁₀) (tr31
    X₅ X₆ X₈ X₉ X₁₀))) (tr35 X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tr37 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tr38 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₉))) (Obj.atom (some
    X₆)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tr39 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₉)))
    (Obj.atom (some X₆))) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tr40 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tr41 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₅))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tr42 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tr39 X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tr40 X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom
    (some X₆)) (tr41 X₅ X₆ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tr43 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tr36 X₅ X₆ X₈ X₉ X₁₀) (Word.comp (Word.comp (tr37 X₅ X₆ X₈ X₉ X₁₀) (tr38 X₅ X₆ X₈ X₉
    X₁₀)) (tr42 X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tr44 (X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tr17 X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tr18 X₅ X₆ X₈ X₉ X₁₀) (tr19 X₅ X₆ X₈ X₉
    X₁₀))) (Word.comp (tr29 X₅ X₆ X₈ X₉ X₁₀) (tr43 X₅ X₆ X₈ X₉ X₁₀)))

end Pieces

section Hole₇Six
variable (X₅ X₆ X₈ X₉ X₁₀ : B)

/-- The template of `Π'_J` with the strand `X₇ = pA`, the slot of the family `σ_Z` of `def_3_fold_twisting_gamma2` (the segment of `pA` between `P` and the input of `C*_a`) as the hole: `(sixTemplateJ₇ …).fill X₇ = sixWordJ …` by `rfl`. -/
def sixTemplateJ₇ (X₅ X₆ X₈ X₉ X₁₀ : B) : Word ((Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))) ((Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))) :=
(tr16 X₅ X₆ X₈ X₉ X₁₀)

/-- The template of `Π4'` with the strand `X₇` as the hole. -/
def sixTemplateC4₇ (X₅ X₆ X₈ X₉ X₁₀ : B) : Word ((Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))) ((Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))) :=
(Word.comp (tr5 X₅ X₆ X₈ X₉ X₁₀) (tr44 X₅ X₆ X₈ X₉ X₁₀))

/-- `sixWordJ` is the filling of its template with the hole at X₇. -/
theorem sixWordJ_eq_fill₇ (X₇ : B) : sixWordJ X₅ X₆ X₇ X₈ X₉ X₁₀ = (sixTemplateJ₇ X₅ X₆ X₈ X₉ X₁₀).fill X₇ := rfl

/-- `sixWordC4` is the filling of its template with the hole at X₇. -/
theorem sixWordC4_eq_fill₇ (X₇ : B) : sixWordC4 X₅ X₆ X₇ X₈ X₉ X₁₀ = (sixTemplateC4₇ X₅ X₆ X₈ X₉ X₁₀).fill X₇ := rfl

/-- **`Ξ'` is natural in the 1-cell on the strand X₇** (the node's step 9, part (ii); the slot: `X₇ = pA`, the slot of the family `σ_Z` of `def_3_fold_twisting_gamma2` (the segment of `pA` between `P` and the input of `C*_a`)): for
`f : X₇ ⟶ X₇'`, placing `f` on the strand before the cell at `X₇'` and transporting it through `Π4'` (`Word.transport`)
equals transporting it through `Π'_J` and placing it after the cell at `X₇`. Proof (step 9, under the quasistrict ruling of 2026-10-30: every structure 2-cell is a cast): both sides of
the square are casts, and two parallel casts are equal (`IsCast.ext`). `Ξ'` at `X₅` and at `X₅'` are casts (`tsn_isCast_sixStrandBraidCompat`, module `ThreeFoldBraidCompat.G1IsCastParts`):
every cell of the chain is a cast — `rebr` by `rebr_isCast`, the hexagon variants `hexRVar₁`, `hexSVar₁` by
`isCast_hexRVar₁`, `isCast_hexSVar₁`, the syllepsis by `isCast_syllepsis`, the pseudonaturality of `b` at an identity on one
side by QS.2 (`isCast_braidNat_id_fst/snd`), the interchange of two block words by `isCast_blockInterchange_eval`, the
associators and unitors of `B` by strictness — and casts are closed under `≪≫`, `.symm`, whiskering and `⊗` on 2-cells
(`tlIso`, `trIso`). The two transports of the one-hole templates are casts (`Word.transport_isCast`, module
`ThreeFoldBraidCompat.TransportCast`), so each side is a composite of a whiskered cast and a cast (`IsCast.comp`,
`IsCast.whiskerLeft`, `IsCast.whiskerRight`). No modification axiom of `R`, `S`, `ν` and no compositor axiom of `b` is used. -/
theorem sixStrandBraidCompat_natural₇ {X₇ X₇' : B} (f : X₇ ⟶ X₇') :
    ((Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))).hom f ◁ (sixStrandBraidCompat X₅ X₆ X₇' X₈ X₉ X₁₀).hom ≫ ((sixTemplateC4₇ X₅ X₆ X₈ X₉ X₁₀).transport f).hom =
      ((sixTemplateJ₇ X₅ X₆ X₈ X₉ X₁₀).transport f).hom ≫ (sixStrandBraidCompat X₅ X₆ X₇ X₈ X₉ X₁₀).hom ▷ ((Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))).hom f := by
  exact IsCast.ext
    (IsCast.comp (IsCast.whiskerLeft _ (tsn_isCast_sixStrandBraidCompat X₅ X₆ X₇' X₈ X₉ X₁₀))
      (Word.transport_isCast f (sixTemplateC4₇ X₅ X₆ X₈ X₉ X₁₀)))
    (IsCast.comp (Word.transport_isCast f (sixTemplateJ₇ X₅ X₆ X₈ X₉ X₁₀))
      (IsCast.whiskerRight (tsn_isCast_sixStrandBraidCompat X₅ X₆ X₇ X₈ X₉ X₁₀) _))

end Hole₇Six

section Pieces

variable {B : Type u} [Bicategory.{w, v} B]

/-- a piece of a coherence word (generated) -/
abbrev tq0 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq1 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq2 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tq0 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq1 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq3 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₇)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq4 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq2 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq3
    X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq5 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₃)) (Obj.atom (some X₄)) (Obj.tensor (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom
    (some X₈))))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq6 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₃)) (Word.whiskerL (Obj.atom (some X₄)) (tq4 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀))) (tq5 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq7 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom
    (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq8 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (tq6 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq7 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq9 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈))))))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq10 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (tq8 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq9 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq11 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some
    X₈))))))

/-- a piece of a coherence word (generated) -/
abbrev tq12 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Word.whiskerR (tq11 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq13 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq14 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₃))
    (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq15 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom
    (some X₇)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.atom
    (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq16 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq17 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.atom (some X₈)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq18 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₈)) (Word.assoc (Obj.atom (some X₃)) (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq19 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq17 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (tq18 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq20 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq16 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tq19 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq21 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq15 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B)) (tq20
    X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq22 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (tq14 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq21 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq23 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq13 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tq22 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq24 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq10 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq12 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq23 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq25 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₃)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq26 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.atom (some X₈)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq27 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (Word.whiskerL (Obj.atom (some X₈)) (tq25 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))) (tq26 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq28 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq29 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tq27 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq28 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq30 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₇)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₃))
    (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq31 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq29 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq30
    X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq32 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈))))) (Obj.tensor
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq33 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (tq31 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq32 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq34 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom
    (some X₈)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq35 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (tq33 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq34 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq36 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq37 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.atom (some X₈))))))) (tq36 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq38 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some
    X₈)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq39 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈))))) (Obj.tensor (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some
    X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq40 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom
    (some X₇)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom
    (some X₁₀))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq41 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq42 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.atom (some X₈)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₉)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq43 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₈)) (Word.assoc (Obj.atom (some X₉)) (Obj.atom (some X₁₀))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq44 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq42 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (tq43 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq45 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq41 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tq44 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq46 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq40 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B)) (tq45
    X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq47 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq39 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₂)) (tq46 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq48 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq38 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tq47 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq49 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq35 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq37 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq48 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq50 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tq51 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tq52 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tq50 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq51 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq53 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₇)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tq54 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq52 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq53
    X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq55 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom
    (some X₈))))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq56 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (tq54 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))) (tq55 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq57 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom
    (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tq58 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some
    X₈))))))

/-- a piece of a coherence word (generated) -/
abbrev tq59 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (tq58 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tq60 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₁))
    (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tq61 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom
    (some X₇)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₁)) (Obj.atom
    (some X₂))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq62 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom
    (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq63 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.atom (some X₈)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some
    X₁₀)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq64 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tq65 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq63 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (Word.whiskerL
    (Obj.atom (some X₈)) (tq64 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq66 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq62 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tq65 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq67 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq61 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B)) (tq66
    X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq68 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq59 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq60 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq67 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq69 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tq56 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq57 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (tq68 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq70 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₉)) (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₃))
    (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq71 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq72 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (tq70 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq71 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq73 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₈)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))) (Obj.tensor (Obj.atom (some
    X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq74 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₈)) (Word.whiskerL (Obj.atom (some X₁)) (tq72 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))) (tq73 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq75 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom
    (some X₁₀)))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq76 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (tq74 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq75 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq77 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom
    (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq78 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tq76 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq77 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq79 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁))))) (Obj.tensor
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq80 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq78 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq79
    X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq81 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀)))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq82 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁))))))
    (tq81 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq83 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom
    (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁))))) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.atom (some X₂))) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq84 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom
    (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq85 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.atom
    (some X₂))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq86 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₈)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq87 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq88 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tq89 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁)) (Word.comp (tq87 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq88 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq90 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq86 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₈)) (tq89 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq91 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq85 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (tq90 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq92 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq84 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tq91 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq93 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq83 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B)) (tq92
    X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq94 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq80 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq82 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq93 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq95 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq49 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq69 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq94 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq96 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq97 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₇))) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq98 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq96 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq97
    X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq99 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₆)) (Obj.atom (some X₇)))) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq100 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₄)) (tq98 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq99 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq101 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇))))) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq102 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₃)) (tq100 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq101 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq103 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₆)) (Obj.atom (some X₇)))))) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq104 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (tq102 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))) (tq103 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq105 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇))))))

/-- a piece of a coherence word (generated) -/
abbrev tq106 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (tq105 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq107 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.atom (some X₇))))) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq108 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇))))) (Obj.atom (some X₃)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq109 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₆)) (Obj.atom (some X₇)))) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq110 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇)))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq111 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₃))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq112 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq110 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tq111 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq113 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq109 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₄)) (tq112 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq114 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (tq108 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq113 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq115 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq107 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tq114 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq116 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (tq106 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq115 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq117 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₃))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq118 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₇))) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq119 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq117 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (tq118 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq120 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₆)) (Obj.atom (some X₇)))) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq121 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₄)) (tq119 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq120 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq122 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom
    (some X₇))))) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq123 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (tq121 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))) (tq122 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq124 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₆)) (Obj.atom (some X₇)))))

/-- a piece of a coherence word (generated) -/
abbrev tq125 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (tq124 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq126 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇))))
    (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq127 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom
    (some X₇)))) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq128 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇)))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq129 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq130 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq128 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tq129 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq131 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (tq127 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq130 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq132 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq126 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tq131 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq133 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (tq125 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq132 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq134 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₃)) (Word.assocInv (Obj.atom (some X₈)) (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq135 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₄)) (Obj.atom (some X₃)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq136 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₄)) (tq134 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq135 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq137 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (some X₃)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq138 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (tq136 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq137 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq139 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₄)) (Obj.atom (some X₃)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq140 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tq138 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq139 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq141 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (some X₃))))) (Obj.tensor
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq142 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq140 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (tq141 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq143 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄))
    (Obj.atom (some X₃)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₉)))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq144 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (tq142 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq143 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq145 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor
    (Obj.atom (some X₄)) (Obj.atom (some X₃))))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq146 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (tq144 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq145 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq147 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (some X₃)))))))) (Word.whiskerR (Word.braid
    (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq148 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor
    (Obj.atom (some X₄)) (Obj.atom (some X₃))))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq149 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (some
    X₃)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₈))) (Obj.atom (some
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq150 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom
    (some X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (some X₃))))) (Obj.tensor (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq151 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₄)) (Obj.atom (some X₃)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq152 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (some X₃)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq153 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₄)) (Obj.atom (some X₃)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq154 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₃)) (Word.assoc (Obj.atom (some X₉)) (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq155 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq153 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₄)) (tq154 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq156 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq152 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (tq155 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq157 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq151 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tq156 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq158 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq150 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tq157 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq159 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq149 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₂)) (tq158 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq160 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq148 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tq159 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq161 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq146 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq147 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq160 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq162 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev tq163 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.atom (some X₆))) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))))

/-- a piece of a coherence word (generated) -/
abbrev tq164 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (tq162 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))) (tq163 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq165 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom
    (none : Option B)) (Obj.atom (some X₆))) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor
    (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev tq166 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.atom (some X₆))))

/-- a piece of a coherence word (generated) -/
abbrev tq167 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (tq166 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor
    (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev tq168 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₆))) (Obj.tensor (Obj.atom
    (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev tq169 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some X₆)) (Obj.tensor (Obj.tensor (Obj.atom
    (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))))

/-- a piece of a coherence word (generated) -/
abbrev tq170 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev tq171 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.whiskerL (Obj.atom (some X₆)) (tq170 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq172 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq168 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq169 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq171 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq173 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tq164 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq165 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (Word.comp (tq167 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq172 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq174 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq175 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₄))) (Obj.atom (some X₃))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq176 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (tq174 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq175 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq177 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₇)) (Obj.atom (some X₄))) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq178 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (tq176 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq177 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq179 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₄))) (Obj.atom
    (some X₃))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom
    (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq180 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tq178 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq179 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq181 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₁)) (Obj.atom (some X₂)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom
    (some X₇)) (Obj.atom (some X₄))) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq182 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq180 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (tq181 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq183 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₄))) (Obj.atom
    (some X₃))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom
    (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq184 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))))) (tq183 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉
    X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq185 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom
    (some X₁)) (Obj.atom (some X₂)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor
    (Obj.atom (some X₇)) (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq186 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom
    (some X₄)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom
    (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq187 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₃)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq188 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₄)))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq189 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq190 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq188 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₃)) (tq189 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq191 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq187 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁))
    (Word.whiskerL (Obj.atom (some X₂)) (tq190 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq192 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq186 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tq191 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq193 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq185 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tq192 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq194 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq182 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq184 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq193 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq195 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq196 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.atom (some X₇))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq197 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁)) (Word.comp (tq195 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq196 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq198 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.atom (some X₇))) (Obj.tensor (Obj.atom (some
    X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq199 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tq197 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq198 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq200 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₁))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))
    (Obj.atom (some X₇))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq201 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq199 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (tq200 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq202 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.atom
    (some X₇))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq203 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.atom (some X₁)))) (tq202 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq204 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom
    (some X₃)))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq205 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))) (Obj.tensor (Obj.atom (some
    X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq206 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq207 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tq208 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq206 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (tq207 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq209 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq205 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆))
    (Word.whiskerL (Obj.atom (some X₁)) (tq208 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq210 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq204 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tq209 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq211 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq201 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq203 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq210 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq212 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₃)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq213 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq214 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (tq212 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq213 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq215 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some
    X₃)) (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq216 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (tq214 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq215 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq217 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄))))) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq218 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁)) (Word.comp (tq216 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq217 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq219 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃))
    (Obj.atom (some X₄))))) (Obj.atom (some X₉))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom
    (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq220 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tq218 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq219 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq221 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₁))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq222 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq220 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (tq221 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq223 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄))))) (Obj.atom (some X₉)))

/-- a piece of a coherence word (generated) -/
abbrev tq224 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.atom (some X₁)))) (Word.whiskerR (tq223 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq225 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor
    (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq226 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄)))))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq227 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))) (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq228 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some
    X₃)) (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq229 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq230 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.assoc (Obj.atom (some X₃)) (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq231 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₇)) (Word.comp (tq229 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq230 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq232 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₉)) (Word.comp (tq228 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq231 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq233 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁)) (Word.comp (tq227 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq232 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq234 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq226 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tq233 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq235 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq225 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tq234 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq236 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq222 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq224 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq235 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq237 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq238 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq239 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (tq237 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq238 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq240 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.atom (some X₃)))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq241 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₉)) (tq239 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq240 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq242 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))))) (Obj.tensor (Obj.atom (some
    X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq243 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (tq241 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq242 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq244 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some
    X₃)))))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq245 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tq243 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq244 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq246 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))))))) (Obj.tensor (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq247 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq245 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (tq246 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq248 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))))))) (Word.braid (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tq249 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom
    (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (some X₃))))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq250 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some
    X₃)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some
    X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq251 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))))) (Obj.tensor (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq252 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.atom (some X₃)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq253 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq254 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.atom (some X₃)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq255 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₃)) (Word.assoc (Obj.atom (some X₈)) (Obj.atom (some X₁₀))
    (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq256 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq254 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₂)) (tq255 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq257 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq253 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (tq256 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq258 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq252 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₉)) (tq257 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq259 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq251 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tq258 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq260 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq250 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tq259 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq261 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq249 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tq260 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq262 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq247 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq248 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq261 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq263 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄))))))))

/-- a piece of a coherence word (generated) -/
abbrev tq264 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom (some X₇))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq265 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₆)) (Word.comp (tq263 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq264 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq266 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some X₆)) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom (some X₇))) (Obj.tensor
    (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄))))))))

/-- a piece of a coherence word (generated) -/
abbrev tq267 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq265 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (tq266 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq268 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom
    (some X₇))) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq269 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₆))) (tq268 X₁ X₂ X₃ X₄
    X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq270 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some X₆)) (Obj.tensor (Obj.tensor (Obj.atom
    (some X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))) (Obj.tensor (Obj.atom
    (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₁₀)) (Obj.atom (some X₄))))))))

/-- a piece of a coherence word (generated) -/
abbrev tq271 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq272 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom
    (some X₁₀)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq273 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq271 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (tq272 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq274 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.whiskerL (Obj.atom (some X₆)) (tq273 X₁ X₂ X₃
    X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq275 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq269 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq270 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq274 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq276 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₃)) (Word.assocInv (Obj.atom (some X₈)) (Obj.atom (some X₁₀))
    (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq277 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.atom (some X₃)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq278 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (tq276 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq277 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq279 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄)))

/-- a piece of a coherence word (generated) -/
abbrev tq280 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₉)) (Word.comp (tq278 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq279 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq281 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq282 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (tq280 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq281 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq283 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq284 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (tq282 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq283 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq285 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₉)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₂))
    (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))) (Obj.atom
    (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq286 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tq284 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq285 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq287 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))))) (Obj.tensor
    (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq288 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq286 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (tq287 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq289 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq290 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))))))
    (Word.whiskerR (tq289 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq291 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom
    (some X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))))) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₂))
    (Obj.atom (some X₃)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq292 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₉)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))) (Obj.atom
    (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq293 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (some X₃)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq294 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some
    X₃)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq295 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.atom (some X₃))) (Obj.atom (some X₄)))

/-- a piece of a coherence word (generated) -/
abbrev tq296 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₈)) (Obj.atom (some X₁₀)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₂)) (Obj.atom (some X₃))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq297 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁₀)) (Word.assoc (Obj.atom (some X₂)) (Obj.atom (some X₃))
    (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tq298 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq296 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₈)) (tq297 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq299 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₉)) (Word.comp (tq295 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq298 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq300 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq294 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tq299 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq301 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq293 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (tq300 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq302 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq292 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tq301 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq303 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq291 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tq302 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq304 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq288 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq290 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq303 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq305 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq306 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tq307 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₇)) (Word.comp (tq305 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq306 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq308 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom (some X₈))) (Obj.tensor (Obj.atom (some
    X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some
    X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq309 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tq307 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)) (tq308 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq310 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₇))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.atom (some X₈))) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq311 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tq309 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (tq310 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq312 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom
    (some X₈))) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tq313 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.atom (some X₇)))) (tq312 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq314 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom
    (some X₉)))) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq315 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))) (Obj.tensor (Obj.atom (some
    X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some
    X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tq316 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tq317 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tq318 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq316 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₈)) (tq317 X₁ X₂
    X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq319 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq315 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆))
    (Word.whiskerL (Obj.atom (some X₇)) (tq318 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tq320 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq314 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tq319 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq321 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq311 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq313 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq320 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq322 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tq267 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq275 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (Word.comp (tq304 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq321 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq323 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq236 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq262 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq322 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq324 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq194 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq211 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq323 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq325 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (tq161 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (tq173 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)
    (tq324 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tq326 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tq123 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq133 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (tq325 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tq327 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tq104 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq116 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
    (tq326 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

end Pieces

section Hole₅Ten
variable (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B)

/-- The template of `Π_J` with the strand `X₅ = ccA`, the slot of the family `ρ_Z` of `def_3_fold_twisting_gamma1` (the segment of `ccA` before `P`, the left pentagon residue `lem_compare_3_shadows_rearrangement_compat`) and of `σ_Z` of `def_3_fold_twisting_gamma2` (the segment of `ccA` between `E_d`'s insertion point and `M`) as the hole: `(tenTemplateJ …).fill X₅ = tenWordJ …` by `rfl`. -/
def tenTemplateJ (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) : Word ((Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))))))) ((Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))))))) :=
(Word.comp (tq24 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀) (tq95 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))

/-- The template of `Π'` with the strand `X₅` as the hole. -/
def tenTemplateC2 (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) : Word ((Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))))))) ((Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))))))) :=
(tq327 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)

/-- `tenWordJ` is the filling of its template with the hole at X₅. -/
theorem tenWordJ_eq_fill (X₅ : B) : tenWordJ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = (tenTemplateJ X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀).fill X₅ := rfl

/-- `tenWordC2` is the filling of its template with the hole at X₅. -/
theorem tenWordC2_eq_fill (X₅ : B) : tenWordC2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = (tenTemplateC2 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀).fill X₅ := rfl

/-- **`Ξ` is natural in the 1-cell on the strand X₅** (the node's step 9, part (i); the slot: `X₅ = ccA`, the slot of the family `ρ_Z` of `def_3_fold_twisting_gamma1` (the segment of `ccA` before `P`, the left pentagon residue `lem_compare_3_shadows_rearrangement_compat`) and of `σ_Z` of `def_3_fold_twisting_gamma2` (the segment of `ccA` between `E_d`'s insertion point and `M`)): for
`f : X₅ ⟶ X₅'`, placing `f` on the strand before the cell at `X₅'` and transporting it through `Π'` (`Word.transport`)
equals transporting it through `Π_J` and placing it after the cell at `X₅`. Proof (step 9, under the quasistrict ruling of 2026-10-30: every structure 2-cell is a cast): both sides of
the square are casts, and two parallel casts are equal (`IsCast.ext`). `Ξ` at the two 0-cells of the slot is a cast (`IsCastIso.symm` of `tsn_isCast_tenStrandBraidCompatChain`, module
`ThreeFoldBraidCompat.G1IsCastParts`, the chain of the eight parts):
every cell of the chain is a cast — `rebr` by `rebr_isCast`, the hexagon variants `hexRVar₁`, `hexSVar₁` by
`isCast_hexRVar₁`, `isCast_hexSVar₁`, the syllepsis by `isCast_syllepsis`, the pseudonaturality of `b` at an identity on one
side by QS.2 (`isCast_braidNat_id_fst/snd`), the interchange of two block words by `isCast_blockInterchange_eval`, the
associators and unitors of `B` by strictness — and casts are closed under `≪≫`, `.symm`, whiskering and `⊗` on 2-cells
(`tlIso`, `trIso`). The two transports of the one-hole templates are casts (`Word.transport_isCast`, module
`ThreeFoldBraidCompat.TransportCast`), so each side is a composite of a whiskered cast and a cast (`IsCast.comp`,
`IsCast.whiskerLeft`, `IsCast.whiskerRight`). No modification axiom of `R`, `S`, `ν` and no compositor axiom of `b` is used. -/
theorem tenStrandBraidCompat_natural {X₅ X₅' : B} (f : X₅ ⟶ X₅') :
    ((Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))))))).hom f ◁ (tenStrandBraidCompat X₁ X₂ X₃ X₄ X₅' X₆ X₇ X₈ X₉ X₁₀).hom ≫ ((tenTemplateC2 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀).transport f).hom =
      ((tenTemplateJ X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀).transport f).hom ≫ (tenStrandBraidCompat X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).hom ▷ ((Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))))))).hom f := by
  exact IsCast.ext
    (IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.symm (tsn_isCast_tenStrandBraidCompatChain X₁ X₂ X₃ X₄ X₅' X₆ X₇ X₈ X₉ X₁₀)))
      (Word.transport_isCast f (tenTemplateC2 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀)))
    (IsCast.comp (Word.transport_isCast f (tenTemplateJ X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀))
      (IsCast.whiskerRight (IsCastIso.symm (tsn_isCast_tenStrandBraidCompatChain X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) _))

end Hole₅Ten

section Pieces

variable {B : Type u} [Bicategory.{w, v} B]

/-- a piece of a coherence word (generated) -/
abbrev ts0 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts1 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts2 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (ts0 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts1 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts3 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts4 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts2 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts3 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts5 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.whiskerL (Obj.atom (some X₄)) (ts4 X₁ X₂ X₄ X₅
    X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts6 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some X₄)) (Obj.tensor (Obj.tensor
    (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts7 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))) (Obj.tensor
    (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts8 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (ts5 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts6 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts7
    X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts9 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₅))
    (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈))))))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts10 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (ts8 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀))) (ts9 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts11 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom
    (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some
    X₈))))))

/-- a piece of a coherence word (generated) -/
abbrev ts12 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Word.whiskerR (ts11 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts13 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts14 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₇)) (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts15 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom
    (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts16 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts17 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.atom (some X₈)) (Obj.tensor (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts18 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts19 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts17 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (Word.whiskerL
    (Obj.atom (some X₈)) (ts18 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts20 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts16 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (ts19 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts21 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts15 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts20 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts22 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (ts14 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts21 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts23 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts13 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (ts22 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts24 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts10 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts12 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts23 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts25 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts26 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.atom (some X₈)) (Obj.tensor (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts27 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (Word.whiskerL (Obj.atom (some X₈)) (ts25 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))) (ts26 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts28 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts29 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (ts27 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts28 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts30 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom
    (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts31 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts29 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts30 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts32 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈))))) (Obj.tensor (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts33 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (ts31 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts32 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts34 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some
    X₈)))))) (Obj.tensor (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts35 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (ts33 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts34 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts36 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts37 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.atom (some X₈))))))) (ts36 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts38 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some
    X₈)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts39 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈))))) (Obj.tensor (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts40 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts41 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom
    (none : Option B)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts42 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.atom (some X₈)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₉)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts43 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts44 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts42 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (Word.whiskerL
    (Obj.atom (some X₈)) (ts43 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts45 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts41 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (ts44 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts46 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts40 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts45 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts47 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts39 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₂)) (ts46 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts48 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts38 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (ts47 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts49 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts35 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts37 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts48 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts50 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some
    X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev ts51 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom
    (none : Option B)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev ts52 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (ts50 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts51 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts53 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some
    X₁₀)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev ts54 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts52 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts53 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts55 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some
    X₈))))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts56 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (ts54 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))) (ts55 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts57 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom
    (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some
    X₈))))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev ts58 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some
    X₈))))))

/-- a piece of a coherence word (generated) -/
abbrev ts59 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (ts58 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev ts60 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₇)) (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom
    (some X₂))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev ts61 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some
    X₂))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts62 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts63 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.atom (some X₈)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some
    X₁₀)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts64 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some
    X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev ts65 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts63 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (Word.whiskerL
    (Obj.atom (some X₈)) (ts64 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts66 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts62 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (ts65 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts67 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts61 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts66 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts68 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts59 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts60 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts67 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts69 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (ts56 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts57 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))
    (ts68 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts70 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₉)) (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (none : Option
    B)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts71 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts72 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (ts70 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts71 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts73 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₈)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts74 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₈)) (Word.whiskerL (Obj.atom (some X₁)) (ts72 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))) (ts73 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts75 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom
    (some X₁₀)))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts76 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (ts74 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts75 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts77 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts78 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (ts76 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts77 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts79 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁))))) (Obj.tensor (Obj.tensor
    (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts80 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts78 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts79 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts81 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀)))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts82 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁)))))) (ts81 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts83 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁))))) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.atom (some X₂))) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts84 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts85 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.atom
    (some X₂))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts86 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₈)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom
    (none : Option B)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts87 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts88 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev ts89 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁)) (Word.comp (ts87 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts88 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts90 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts86 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₈)) (ts89 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts91 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts85 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (ts90 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts92 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts84 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (ts91 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts93 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts83 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts92 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts94 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts80 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts82 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts93 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts95 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts49 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts69 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts94 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts96 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts97 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇)))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts98 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts96 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts97 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts99 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.atom (some X₇)))) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts100 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₄)) (ts98 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts99 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts101 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor
    (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇))))) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts102 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (ts100 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))
    (ts101 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts103 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor
    (Obj.atom (some X₆)) (Obj.atom (some X₇)))))) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts104 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (ts102 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))) (ts103 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts105 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom
    (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇))))))

/-- a piece of a coherence word (generated) -/
abbrev ts106 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (ts105 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts107 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.atom (some X₇))))) (Obj.atom (none : Option B))) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts108 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor
    (Obj.atom (some X₆)) (Obj.atom (some X₇))))) (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts109 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.atom (some X₇)))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts110 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇)))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts111 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts112 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts110 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts111 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts113 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts109 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₄)) (ts112 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts114 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (ts108 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts113 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts115 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts107 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (ts114 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts116 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (ts106 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts115 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts117 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (none : Option
    B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts118 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇)))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts119 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts117 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts118 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts120 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.atom (some X₇)))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts121 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₄)) (ts119 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts120 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts122 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₇))))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts123 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (ts121 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))) (ts122 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts124 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.atom (some X₇)))))

/-- a piece of a coherence word (generated) -/
abbrev ts125 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (ts124 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts126 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇)))) (Obj.atom (some
    X₄))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts127 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₇)))) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts128 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇)))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts129 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts130 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts128 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts129 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts131 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (ts127 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts130 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts132 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts126 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (ts131 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts133 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (ts125 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts132 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts134 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.assocInv (Obj.atom (some X₈)) (Obj.atom (some
    X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts135 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₄)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts136 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₄)) (ts134 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts135 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts137 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (none : Option
    B))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts138 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (ts136 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts137 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts139 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₄)) (Obj.atom (none : Option B)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom
    (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts140 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (ts138 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts139 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts141 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (none : Option B))))) (Obj.tensor
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts142 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts140 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts141 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts143 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (none :
    Option B)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom
    (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts144 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (ts142 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts143 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts145 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.atom (none : Option B))))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts146 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (ts144 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts145 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts147 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (none : Option B)))))))) (Word.whiskerR
    (Word.braid (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts148 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.atom (none : Option B))))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts149 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (none :
    Option B)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₈))) (Obj.atom
    (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts150 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (none : Option B))))) (Obj.tensor
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts151 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₄)) (Obj.atom (none : Option B)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom
    (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts152 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (none : Option B)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts153 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₄)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts154 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.assoc (Obj.atom (some X₉)) (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts155 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts153 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₄)) (ts154 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts156 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts152 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (ts155 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts157 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts151 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (ts156 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts158 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts150 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts157 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts159 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts149 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₂)) (ts158 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts160 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts148 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (ts159 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts161 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts146 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts147 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts160 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts162 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev ts163 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₅)) (Obj.atom (some X₆))) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))))

/-- a piece of a coherence word (generated) -/
abbrev ts164 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (ts162 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))) (ts163 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts165 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom
    (some X₅)) (Obj.atom (some X₆))) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev ts166 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.atom (some X₆))))

/-- a piece of a coherence word (generated) -/
abbrev ts167 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (ts166 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor
    (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev ts168 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₅)) (Obj.atom (some X₆))) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev ts169 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.atom (some X₆)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))))

/-- a piece of a coherence word (generated) -/
abbrev ts170 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev ts171 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts169 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅))
    (Word.whiskerL (Obj.atom (some X₆)) (ts170 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts172 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts167 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts168 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts171 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts173 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (ts164 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts165 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))
    (ts172 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts174 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option
    B)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts175 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₄))) (Obj.atom (none : Option
    B)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts176 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (ts174 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts175 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts177 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₇)) (Obj.atom (some X₄))) (Obj.atom (none : Option B))) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts178 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (ts176 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts177 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts179 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₄))) (Obj.atom
    (none : Option B))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts180 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (ts178 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts179 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts181 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₂)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₇))
    (Obj.atom (some X₄))) (Obj.atom (none : Option B))) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts182 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts180 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts181 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts183 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₄))) (Obj.atom
    (none : Option B))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts184 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₁)) (Obj.atom (some X₂))))) (ts183 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts185 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₂)))) (Obj.tensor (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₇)) (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts186 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂)))
    (Obj.tensor (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts187 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts188 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₇)) (Obj.atom (some X₄)))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts189 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts190 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts188 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (ts189 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts191 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts187 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁))
    (Word.whiskerL (Obj.atom (some X₂)) (ts190 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts192 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts186 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (ts191 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts193 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts185 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts192 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts194 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts182 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts184 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts193 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts195 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts196 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B))) (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts197 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁)) (Word.comp (ts195 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts196 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts198 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (none : Option B))) (Obj.atom (some X₇))) (Obj.tensor
    (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts199 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (ts197 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts198 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts200 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B)))
    (Obj.atom (some X₇))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts201 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts199 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts200 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts202 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B)))
    (Obj.atom (some X₇))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts203 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₁)))) (ts202 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts204 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom
    (none : Option B)))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts205 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B)))) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts206 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B)))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts207 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev ts208 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts206 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (ts207 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts209 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts205 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆))
    (Word.whiskerL (Obj.atom (some X₁)) (ts208 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts210 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts204 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts209 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts211 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts201 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts203 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts210 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts212 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts213 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some
    X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts214 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (ts212 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts213 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts215 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts216 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (ts214 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts215 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts217 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄))))) (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts218 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁)) (Word.comp (ts216 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts217 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts219 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option
    B)) (Obj.atom (some X₄))))) (Obj.atom (some X₉))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom
    (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts220 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (ts218 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts219 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts221 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))))) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts222 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts220 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts221 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts223 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄))))) (Obj.atom (some X₉)))

/-- a piece of a coherence word (generated) -/
abbrev ts224 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₁)))) (Word.whiskerR (ts223 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts225 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor
    (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))))))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts226 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom
    (none : Option B)) (Obj.atom (some X₄)))))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts227 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))))) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts228 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts229 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts230 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts231 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts229 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₂)) (ts230 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts232 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts228 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (ts231 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts233 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts227 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₉)) (ts232 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts234 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts226 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆))
    (Word.whiskerL (Obj.atom (some X₁)) (ts233 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts235 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts225 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts234 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts236 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts222 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts224 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts235 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts237 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some
    X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts238 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option
    B))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts239 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (ts237 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts238 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts240 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.atom (none : Option B)))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts241 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₉)) (ts239 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts240 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts242 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B))))) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts243 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (ts241 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts242 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts244 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none :
    Option B)))))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom
    (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts245 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (ts243 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts244 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts246 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom
    (some X₂)) (Obj.atom (none : Option B))))))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts247 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts245 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts246 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts248 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B)))))))) (Word.braid (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev ts249 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom
    (some X₂)) (Obj.atom (none : Option B))))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts250 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none :
    Option B)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom
    (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts251 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B))))) (Obj.tensor
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts252 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.atom (none : Option B)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom
    (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts253 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts254 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts255 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.assoc (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts256 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts254 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₂)) (ts255 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts257 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts253 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (ts256 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts258 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts252 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₉)) (ts257 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts259 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts251 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (ts258 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts260 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts250 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (ts259 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts261 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts249 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts260 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts262 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts247 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts248 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts261 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts263 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₇))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄))))))))

/-- a piece of a coherence word (generated) -/
abbrev ts264 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom (some X₇))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts265 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₆)) (Word.comp (ts263 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts264 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts266 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.atom (some X₆)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom (some X₇))) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₁₀)) (Obj.atom (some X₄))))))))

/-- a piece of a coherence word (generated) -/
abbrev ts267 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts265 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts266 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts268 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom
    (some X₇))) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts269 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.atom (some X₆)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₁₀)) (Obj.atom (some X₄))))))))

/-- a piece of a coherence word (generated) -/
abbrev ts270 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts271 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₁₀)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts272 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts270 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (ts271 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts273 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts269 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅))
    (Word.whiskerL (Obj.atom (some X₆)) (ts272 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts274 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.atom (some X₆))) (ts268 X₁ X₂ X₄
    X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts273 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts275 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.assocInv (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts276 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts277 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (ts275 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts276 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts278 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B))) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄)))

/-- a piece of a coherence word (generated) -/
abbrev ts279 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₉)) (Word.comp (ts277 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts278 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts280 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (none : Option B))) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts281 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (ts279 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts280 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts282 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B)))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts283 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₇)) (ts281 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts282 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts284 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₉)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₂))
    (Obj.atom (none : Option B))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))
    (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts285 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (ts283 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts284 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts286 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))))) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B))) (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts287 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts285 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts286 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts288 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B))) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts289 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))))))
    (Word.whiskerR (ts288 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts290 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))))) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₂))
    (Obj.atom (none : Option B)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts291 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₉)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none : Option B))))
    (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts292 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (none : Option B)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts293 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (none
    : Option B)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts294 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.atom (none : Option B))) (Obj.atom (some X₄)))

/-- a piece of a coherence word (generated) -/
abbrev ts295 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₈)) (Obj.atom (some X₁₀)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₂)) (Obj.atom (none : Option B))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts296 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁₀)) (Word.assoc (Obj.atom (some X₂)) (Obj.atom (none : Option
    B)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev ts297 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts295 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₈)) (ts296 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts298 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₉)) (Word.comp (ts294 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts297 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts299 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts293 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (ts298 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts300 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts292 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₇)) (ts299 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts301 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts291 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (ts300 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts302 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts290 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts301 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts303 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts287 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts289 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts302 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts304 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom
    (none : Option B)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts305 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom
    (none : Option B)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev ts306 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₇)) (Word.comp (ts304 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts305 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts307 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom (some X₈))) (Obj.tensor (Obj.atom (some
    X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom
    (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts308 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (ts306 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts307 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts309 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom
    (some X₈))) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts310 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (ts308 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) (ts309 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts311 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom
    (some X₈))) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev ts312 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₇)))) (ts311 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts313 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₇)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom
    (some X₉)))) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts314 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₇)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))) (Obj.tensor (Obj.atom (some
    X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom
    (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev ts315 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom
    (none : Option B)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev ts316 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some
    X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev ts317 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts315 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₈)) (ts316 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts318 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts314 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆))
    (Word.whiskerL (Obj.atom (some X₇)) (ts317 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev ts319 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts313 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (ts318 X₁ X₂
    X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts320 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts310 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts312 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts319 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts321 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (ts267 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts274 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))
    (Word.comp (ts303 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts320 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts322 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts236 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts262 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts321 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts323 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts194 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts211 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts322 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts324 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (ts161 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (Word.comp (ts173 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)
    (ts323 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev ts325 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (ts123 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts133 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))
    (ts324 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev ts326 (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (ts104 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts116 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))
    (ts325 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

end Pieces

section Hole₃Ten
variable (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B)

/-- The template of `Π_J` with the strand `X₃ = mA`, the slot of the family `ρ'_Z` of `def_3_fold_twisting_gamma1` (the segment of `mA` between `M` and `(E*_b, C*_a)`, the right pentagon residue `lem_compare_3_shadows_rearrangement_compat_right`) as the hole: `(tenTemplateJ₃ …).fill X₃ = tenWordJ …` by `rfl`. -/
def tenTemplateJ₃ (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : Word ((Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))))))) ((Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))))))))) :=
(Word.comp (ts24 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀) (ts95 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))

/-- The template of `Π'` with the strand `X₃` as the hole. -/
def tenTemplateC2₃ (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) : Word ((Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))))))) ((Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))))))))) :=
(ts326 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)

/-- `tenWordJ` is the filling of its template with the hole at X₃. -/
theorem tenWordJ_eq_fill₃ (X₃ : B) : tenWordJ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = (tenTemplateJ₃ X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).fill X₃ := rfl

/-- `tenWordC2` is the filling of its template with the hole at X₃. -/
theorem tenWordC2_eq_fill₃ (X₃ : B) : tenWordC2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = (tenTemplateC2₃ X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).fill X₃ := rfl

/-- **`Ξ` is natural in the 1-cell on the strand X₃** (the node's step 9, part (i); the slot: `X₃ = mA`, the slot of the family `ρ'_Z` of `def_3_fold_twisting_gamma1` (the segment of `mA` between `M` and `(E*_b, C*_a)`, the right pentagon residue `lem_compare_3_shadows_rearrangement_compat_right`)): for
`f : X₃ ⟶ X₃'`, placing `f` on the strand before the cell at `X₃'` and transporting it through `Π'` (`Word.transport`)
equals transporting it through `Π_J` and placing it after the cell at `X₃`. Proof (step 9, under the quasistrict ruling of 2026-10-30: every structure 2-cell is a cast): both sides of
the square are casts, and two parallel casts are equal (`IsCast.ext`). `Ξ` at the two 0-cells of the slot is a cast (`IsCastIso.symm` of `tsn_isCast_tenStrandBraidCompatChain`, module
`ThreeFoldBraidCompat.G1IsCastParts`, the chain of the eight parts):
every cell of the chain is a cast — `rebr` by `rebr_isCast`, the hexagon variants `hexRVar₁`, `hexSVar₁` by
`isCast_hexRVar₁`, `isCast_hexSVar₁`, the syllepsis by `isCast_syllepsis`, the pseudonaturality of `b` at an identity on one
side by QS.2 (`isCast_braidNat_id_fst/snd`), the interchange of two block words by `isCast_blockInterchange_eval`, the
associators and unitors of `B` by strictness — and casts are closed under `≪≫`, `.symm`, whiskering and `⊗` on 2-cells
(`tlIso`, `trIso`). The two transports of the one-hole templates are casts (`Word.transport_isCast`, module
`ThreeFoldBraidCompat.TransportCast`), so each side is a composite of a whiskered cast and a cast (`IsCast.comp`,
`IsCast.whiskerLeft`, `IsCast.whiskerRight`). No modification axiom of `R`, `S`, `ν` and no compositor axiom of `b` is used. -/
theorem tenStrandBraidCompat_natural₃ {X₃ X₃' : B} (f : X₃ ⟶ X₃') :
    ((Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))))))).hom f ◁ (tenStrandBraidCompat X₁ X₂ X₃' X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).hom ≫ ((tenTemplateC2₃ X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).transport f).hom =
      ((tenTemplateJ₃ X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).transport f).hom ≫ (tenStrandBraidCompat X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).hom ▷ ((Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))))))))).hom f := by
  exact IsCast.ext
    (IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.symm (tsn_isCast_tenStrandBraidCompatChain X₁ X₂ X₃' X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))
      (Word.transport_isCast f (tenTemplateC2₃ X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)))
    (IsCast.comp (Word.transport_isCast f (tenTemplateJ₃ X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀))
      (IsCast.whiskerRight (IsCastIso.symm (tsn_isCast_tenStrandBraidCompatChain X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) _))

end Hole₃Ten

section Pieces

variable {B : Type u} [Bicategory.{w, v} B]

/-- a piece of a coherence word (generated) -/
abbrev tu0 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu1 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some
    X₈))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu2 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tu0 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu1 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu3 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu4 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu2 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu3 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu5 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₃)) (Obj.atom (some X₄)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom
    (some X₈))))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu6 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₃)) (Word.whiskerL (Obj.atom (some X₄)) (tu4 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀))) (tu5 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu7 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom
    (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu8 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (tu6 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu7 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu9 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor
    (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₈))))))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu10 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (tu8 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu9 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu11 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom
    (some X₈))))))

/-- a piece of a coherence word (generated) -/
abbrev tu12 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Word.whiskerR (tu11 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu13 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option
    B)) (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu14 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₃))
    (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu15 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.atom
    (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu16 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu17 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some X₈)) (Obj.tensor (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu18 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₈)) (Word.assoc (Obj.atom (some X₃)) (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu19 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu17 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B)) (tu18
    X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu20 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu16 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tu19 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu21 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu15 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (tu20 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu22 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (tu14 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu21 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu23 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu13 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tu22 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu24 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu10 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu12 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu23 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu25 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₃)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu26 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.whiskerL (Obj.atom (some X₈)) (tu25 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu27 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some X₈)) (Obj.tensor (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu28 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₆)) (Word.comp (tu26 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu27 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu29 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some
    X₈))) (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu30 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₅)) (Word.comp (tu28 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu29 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu31 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.atom
    (some X₄))) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu32 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (tu30 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu31 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu33 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₈))))) (Obj.tensor
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu34 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁)) (Word.comp (tu32 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu33 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu35 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom
    (some X₈)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu36 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu37 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option
    B)) (Obj.atom (some X₈))))))) (tu36 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu38 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom
    (some X₈)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu39 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₈))))) (Obj.tensor
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₃))
    (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu40 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom
    (some X₁₀))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu41 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu42 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some X₈)) (Obj.tensor (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu43 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₈)) (Word.assoc (Obj.atom (some X₉)) (Obj.atom (some X₁₀))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu44 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu42 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B)) (tu43
    X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu45 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu41 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tu44 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu46 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu40 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (tu45 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu47 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu39 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₂)) (tu46 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu48 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu38 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tu47 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu49 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tu34 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu35 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))
    (Word.comp (tu37 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu48 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu50 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some
    X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tu51 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some
    X₈))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tu52 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tu50 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu51 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu53 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₁₀)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tu54 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu52 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu53 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu55 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom
    (some X₈))))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu56 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (tu54 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))) (tu55 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu57 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom
    (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tu58 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom
    (some X₈))))))

/-- a piece of a coherence word (generated) -/
abbrev tu59 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (tu58 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tu60 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₈))))) (Obj.tensor (Obj.atom (some X₁))
    (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tu61 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.atom (some X₈)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₁)) (Obj.atom
    (some X₂))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu62 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₈)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom
    (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu63 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some X₈)) (Obj.tensor (Obj.tensor (Obj.atom
    (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₁₀)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu64 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tu65 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.whiskerL (Obj.atom (some X₈)) (tu64 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu66 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₆)) (Word.comp (tu63 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu65 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu67 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₅)) (Word.comp (tu62 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu66 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu68 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu60 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu61 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu67 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu69 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tu56 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu57 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))
    (Word.comp (tu59 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu68 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu70 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₉)) (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₃))
    (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu71 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu72 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (tu70 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu71 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu73 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₈)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))) (Obj.tensor (Obj.atom (some
    X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu74 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₈)) (Word.whiskerL (Obj.atom (some X₁)) (tu72 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))) (tu73 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu75 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁))) (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀)))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu76 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tu74 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu75
    X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu77 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))) (Obj.tensor (Obj.atom (some X₃))
    (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu78 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tu76 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu77 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu79 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁))))) (Obj.tensor
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu80 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu78 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu79 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu81 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀)))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu82 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁)))))) (tu81
    X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu83 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁))))) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.atom (some X₂))) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu84 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom
    (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu85 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.atom
    (some X₂))) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu86 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₈)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu87 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))) (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu88 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))

/-- a piece of a coherence word (generated) -/
abbrev tu89 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁)) (Word.comp (tu87 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu88 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu90 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu86 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₈)) (tu89 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu91 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu85 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B)) (tu90
    X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu92 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu84 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tu91 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu93 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu83 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (tu92 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu94 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu80 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu82 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu93 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu95 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu49 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu69 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu94 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu96 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some
    X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu97 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option
    B))) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu98 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu96 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu97 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu99 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.atom (none : Option B)))) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu100 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₄)) (tu98 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu99 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu101 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option B))))) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu102 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₃)) (tu100 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu101 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu103 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom
    (some X₆)) (Obj.atom (none : Option B)))))) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu104 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (tu102 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))) (tu103 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu105 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option B))))))

/-- a piece of a coherence word (generated) -/
abbrev tu106 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (tu105 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu107 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆))
    (Obj.atom (none : Option B))))) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu108 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor
    (Obj.atom (some X₆)) (Obj.atom (none : Option B))))) (Obj.atom (some X₃)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu109 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.atom (none : Option B)))) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu110 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option B)))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu111 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₃))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu112 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu110 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (tu111 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu113 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu109 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₄)) (tu112 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu114 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (tu108 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu113 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu115 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu107 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tu114 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu116 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (tu106 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu115 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu117 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some
    X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some
    X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu118 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option
    B))) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu119 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu117 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu118 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu120 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.atom (none : Option B)))) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu121 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₄)) (tu119 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu120 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu122 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none :
    Option B))))) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu123 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (tu121 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))) (tu122 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu124 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.atom (none : Option B)))))

/-- a piece of a coherence word (generated) -/
abbrev tu125 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (tu124 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu126 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option B))))
    (Obj.atom (some X₄))) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu127 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none :
    Option B)))) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu128 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option B)))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu129 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu130 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu128 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (tu129 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu131 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (tu127 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu130 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu132 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu126 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tu131 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu133 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (tu125 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu132 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu134 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₃)) (Word.assocInv (Obj.atom (some X₈)) (Obj.atom (some X₉))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu135 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₄)) (Obj.atom (some X₃)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu136 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₄)) (tu134 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu135 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu137 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (some
    X₃))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some
    X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu138 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tu136 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))
    (tu137 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu139 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₄)) (Obj.atom (some X₃)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu140 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tu138 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu139 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu141 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (some X₃))))) (Obj.tensor
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu142 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu140 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu141 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu143 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom
    (some X₃)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom
    (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu144 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (tu142 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu143 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu145 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₄)) (Obj.atom (some X₃))))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu146 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (tu144 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu145 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu147 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option
    B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (some X₃)))))))) (Word.whiskerR (Word.braid
    (Obj.atom (some X₈)) (Obj.atom (some X₉))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu148 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₄)) (Obj.atom (some X₃))))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉))
    (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu149 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some
    X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom
    (some X₃)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₈))) (Obj.atom
    (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu150 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (some X₃))))) (Obj.tensor (Obj.tensor
    (Obj.atom (some X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu151 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.atom (some X₃)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom
    (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu152 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.atom (some X₃)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu153 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₄)) (Obj.atom (some X₃)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₉)) (Obj.atom (some X₈))) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu154 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₃)) (Word.assoc (Obj.atom (some X₉)) (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu155 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu153 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₄)) (tu154 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu156 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu152 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tu155 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu157 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu151 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tu156 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu158 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu150 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (tu157 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu159 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu149 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₂)) (tu158 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu160 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu148 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tu159 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu161 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu146 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu147 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu160 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu162 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option
    B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev tu163 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₅)) (Obj.atom (some X₆))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))))

/-- a piece of a coherence word (generated) -/
abbrev tu164 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (Word.whiskerL (Obj.atom (some X₂)) (tu162 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))) (tu163 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu165 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom
    (some X₅)) (Obj.atom (some X₆))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev tu166 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (some
    X₅)) (Obj.atom (some X₆))))

/-- a piece of a coherence word (generated) -/
abbrev tu167 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (tu166 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev tu168 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₅)) (Obj.atom (some X₆))) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev tu169 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.atom (some X₆)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₂))) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))))

/-- a piece of a coherence word (generated) -/
abbrev tu170 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))))

/-- a piece of a coherence word (generated) -/
abbrev tu171 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu169 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅))
    (Word.whiskerL (Obj.atom (some X₆)) (tu170 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu172 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu167 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu168 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu171 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu173 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tu164 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu165 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))
    (tu172 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu174 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some
    X₃)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu175 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄))) (Obj.atom (some
    X₃)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu176 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.comp (tu174 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu175 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu177 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄))) (Obj.atom (some X₃))) (Obj.tensor
    (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu178 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (tu176 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu177 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu179 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))
    (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu180 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tu178 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu179 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu181 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₂)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (none : Option B))
    (Obj.atom (some X₄))) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu182 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu180 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu181 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu183 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))
    (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu184 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₁)) (Obj.atom (some X₂))))) (tu183 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu185 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.atom (some X₂)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu186 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₂)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu187 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₂)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₃)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom
    (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu188 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu189 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu190 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu188 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₃)) (tu189 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu191 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu187 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁))
    (Word.whiskerL (Obj.atom (some X₂)) (tu190 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu192 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu186 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tu191 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu193 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu185 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (tu192 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu194 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu182 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu184 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu193 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu195 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (none : Option
    B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu196 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.atom (none : Option
    B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu197 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁)) (Word.comp (tu195 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu196 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu198 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.atom (none : Option B))) (Obj.tensor
    (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu199 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tu197 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu198 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu200 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.atom
    (none : Option B))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu201 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu199 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu200 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu202 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.atom
    (none : Option B))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu203 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₁)))) (tu202 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu204 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₂))
    (Obj.atom (some X₃)))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu205 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu206 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))
    (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu207 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))))

/-- a piece of a coherence word (generated) -/
abbrev tu208 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu206 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tu207 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu209 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu205 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆))
    (Word.whiskerL (Obj.atom (some X₁)) (tu208 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu210 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu204 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (tu209 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu211 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu201 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu203 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu210 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu212 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₃)) (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₉))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu213 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))
    (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu214 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (tu212 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu213 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu215 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu216 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tu214 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))
    (tu215 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu217 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))) (Obj.atom (some X₉)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu218 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁)) (Word.comp (tu216 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu217 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu219 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some
    X₃)) (Obj.atom (some X₄))))) (Obj.atom (some X₉))) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu220 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tu218 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu219 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu221 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu222 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu220 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu221 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu223 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))) (Obj.atom (some X₉)))

/-- a piece of a coherence word (generated) -/
abbrev tu224 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some
    X₁)))) (Word.whiskerR (tu223 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu225 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (some X₁)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option B))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu226 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (some X₁)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄)))))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom
    (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu227 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu228 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄)))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu229 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu230 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₂)) (Word.assoc (Obj.atom (some X₃)) (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu231 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.comp (tu229 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu230 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu232 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₉)) (Word.comp (tu228 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu231 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu233 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁)) (Word.comp (tu227 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu232 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu234 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu226 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tu233 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu235 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu225 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (tu234 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu236 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu222 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu224 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu235 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu237 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu238 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some
    X₃))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu239 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tu237 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))
    (tu238 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu240 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (some X₃)))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu241 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₉)) (tu239 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu240 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu242 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))))) (Obj.tensor (Obj.atom
    (some X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu243 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (tu241 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu242 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu244 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom
    (some X₃)))))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom
    (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu245 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tu243 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu244 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu246 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (some X₃))))))) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu247 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu245 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu246 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu248 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option
    B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))))))) (Word.braid (Obj.atom (some
    X₄)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))

/-- a piece of a coherence word (generated) -/
abbrev tu249 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some
    X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (some X₃))))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu250 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some
    X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom
    (some X₃)))))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom
    (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu251 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))))) (Obj.tensor (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu252 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₂)) (Obj.atom (some X₃)))) (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom
    (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu253 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu254 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₂)) (Obj.atom (some X₃)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu255 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₃)) (Word.assoc (Obj.atom (some X₈)) (Obj.atom (some X₁₀))
    (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu256 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu254 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₂)) (tu255 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu257 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu253 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tu256 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu258 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu252 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₉)) (tu257 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu259 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu251 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tu258 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu260 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu250 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tu259 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu261 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu249 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (tu260 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu262 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu247 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu248 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu261 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu263 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option
    B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄))))))))

/-- a piece of a coherence word (generated) -/
abbrev tu264 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom (none : Option
    B)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu265 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₆)) (Word.comp (tu263 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu264 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu266 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.atom (some X₆)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom (none : Option B))) (Obj.tensor
    (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄))))))))

/-- a piece of a coherence word (generated) -/
abbrev tu267 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu265 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu266 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu268 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom
    (none : Option B))) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu269 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.atom (some X₆)) (Obj.tensor (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))) (Obj.tensor (Obj.atom
    (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor
    (Obj.atom (some X₁₀)) (Obj.atom (some X₄))))))))

/-- a piece of a coherence word (generated) -/
abbrev tu270 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu271 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom
    (some X₁₀)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu272 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu270 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tu271 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu273 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu269 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅))
    (Word.whiskerL (Obj.atom (some X₆)) (tu272 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu274 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.atom (some X₆))) (tu268 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu273 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu275 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₃)) (Word.assocInv (Obj.atom (some X₈)) (Obj.atom (some X₁₀))
    (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu276 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₂)) (Obj.atom (some X₃)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu277 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₂)) (tu275 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu276 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu278 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀))) (Obj.atom (some X₄)))

/-- a piece of a coherence word (generated) -/
abbrev tu279 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₉)) (Word.comp (tu277 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu278 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu280 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some
    X₁₀)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu281 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₁)) (tu279 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu280 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu282 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some
    X₉))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu283 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (none : Option B)) (tu281 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))
    (tu282 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu284 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor
    (Obj.atom (some X₁)) (Obj.atom (some X₉)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom
    (some X₂)) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))))
    (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu285 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tu283 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu284 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu286 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none
    : Option B)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))))) (Obj.tensor
    (Obj.tensor (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom
    (some X₈)) (Obj.atom (some X₁₀)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu287 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu285 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu286 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu288 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.braid (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃))) (Obj.tensor (Obj.atom (some
    X₈)) (Obj.atom (some X₁₀))))

/-- a piece of a coherence word (generated) -/
abbrev tu289 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor
    (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))))))
    (Word.whiskerR (tu288 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu290 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none :
    Option B)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))))) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₂))
    (Obj.atom (some X₃)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu291 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom
    (some X₁)) (Obj.atom (some X₉)))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₈))
    (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some X₃)))) (Obj.atom
    (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu292 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.tensor
    (Obj.atom (some X₂)) (Obj.atom (some X₃)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu293 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.tensor (Obj.tensor
    (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some X₂)) (Obj.atom (some
    X₃)))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu294 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀))) (Obj.tensor (Obj.atom (some
    X₂)) (Obj.atom (some X₃))) (Obj.atom (some X₄)))

/-- a piece of a coherence word (generated) -/
abbrev tu295 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₈)) (Obj.atom (some X₁₀)) (Obj.tensor (Obj.tensor (Obj.atom (some
    X₂)) (Obj.atom (some X₃))) (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu296 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₁₀)) (Word.assoc (Obj.atom (some X₂)) (Obj.atom (some X₃))
    (Obj.atom (some X₄))))

/-- a piece of a coherence word (generated) -/
abbrev tu297 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu295 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₈)) (tu296 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu298 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₉)) (Word.comp (tu294 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu297 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu299 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu293 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₁)) (tu298 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu300 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu292 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (none : Option B))
    (tu299 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu301 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu291 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₆)) (tu300 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu302 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu290 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₅)) (tu301 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu303 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu287 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu289 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu302 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu304 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu305 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom (some X₈))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tu306 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (none : Option B)) (Word.comp (tu304 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu305 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu307 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.tensor
    (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom (some X₈))) (Obj.tensor
    (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃))
    (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu308 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₆)) (tu306 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu307 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu309 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assocInv (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option
    B))) (Obj.tensor (Obj.tensor (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.atom (some X₈))) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂))
    (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu310 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.whiskerL (Obj.atom (some X₅)) (tu308 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)) (tu309 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu311 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerR (Word.braid (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉))) (Obj.atom
    (some X₈))) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tu312 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none
    : Option B)))) (tu311 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu313 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.atom (none : Option B)))
    (Obj.tensor (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom
    (some X₉)))) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor
    (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu314 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₆)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.tensor (Obj.atom
    (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))) (Obj.tensor (Obj.atom
    (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom
    (some X₄)))))))

/-- a piece of a coherence word (generated) -/
abbrev tu315 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.atom (some X₉)))
    (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom
    (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tu316 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.assoc (Obj.atom (some X₁)) (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀))
    (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄))))))

/-- a piece of a coherence word (generated) -/
abbrev tu317 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu315 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.whiskerL (Obj.atom (some X₈)) (tu316 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu318 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₆)) (Word.whiskerL (Obj.atom (none : Option B)) (tu317 X₁ X₂ X₃
    X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu319 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.whiskerL (Obj.atom (some X₅)) (Word.comp (tu314 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu318 X₁ X₂
    X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu320 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu312 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu313 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu319 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu321 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu303 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu310 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu320 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu322 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tu267 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu274 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))
    (tu321 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu323 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu236 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu262 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu322 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu324 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu194 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu211 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu323 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu325 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (tu161 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (Word.comp (tu173 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)
    (tu324 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))

/-- a piece of a coherence word (generated) -/
abbrev tu326 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tu123 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu133 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))
    (tu325 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- a piece of a coherence word (generated) -/
abbrev tu327 (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) :=
(Word.comp (Word.comp (tu104 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu116 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))
    (tu326 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

end Pieces

section Hole₇Ten
variable (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B)

/-- The template of `Π_J` with the strand `X₇ = pA`, the slot of the family `σ_Z` of `def_3_fold_twisting_gamma2` (the segment of `pA` between `P` and the input of `C*_a`) as the hole: `(tenTemplateJ₇ …).fill X₇ = tenWordJ …` by `rfl`. -/
def tenTemplateJ₇ (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) : Word ((Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))))))) ((Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))))))) :=
(Word.comp (tu24 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀) (tu95 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))

/-- The template of `Π'` with the strand `X₇` as the hole. -/
def tenTemplateC2₇ (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) : Word ((Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))))))) ((Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))))))) :=
(tu327 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)

/-- `tenWordJ` is the filling of its template with the hole at X₇. -/
theorem tenWordJ_eq_fill₇ (X₇ : B) : tenWordJ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = (tenTemplateJ₇ X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀).fill X₇ := rfl

/-- `tenWordC2` is the filling of its template with the hole at X₇. -/
theorem tenWordC2_eq_fill₇ (X₇ : B) : tenWordC2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ = (tenTemplateC2₇ X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀).fill X₇ := rfl

/-- **`Ξ` is natural in the 1-cell on the strand X₇** (the node's step 9, part (i); the slot: `X₇ = pA`, the slot of the family `σ_Z` of `def_3_fold_twisting_gamma2` (the segment of `pA` between `P` and the input of `C*_a`)): for
`f : X₇ ⟶ X₇'`, placing `f` on the strand before the cell at `X₇'` and transporting it through `Π'` (`Word.transport`)
equals transporting it through `Π_J` and placing it after the cell at `X₇`. Proof (step 9, under the quasistrict ruling of 2026-10-30: every structure 2-cell is a cast): both sides of
the square are casts, and two parallel casts are equal (`IsCast.ext`). `Ξ` at the two 0-cells of the slot is a cast (`IsCastIso.symm` of `tsn_isCast_tenStrandBraidCompatChain`, module
`ThreeFoldBraidCompat.G1IsCastParts`, the chain of the eight parts):
every cell of the chain is a cast — `rebr` by `rebr_isCast`, the hexagon variants `hexRVar₁`, `hexSVar₁` by
`isCast_hexRVar₁`, `isCast_hexSVar₁`, the syllepsis by `isCast_syllepsis`, the pseudonaturality of `b` at an identity on one
side by QS.2 (`isCast_braidNat_id_fst/snd`), the interchange of two block words by `isCast_blockInterchange_eval`, the
associators and unitors of `B` by strictness — and casts are closed under `≪≫`, `.symm`, whiskering and `⊗` on 2-cells
(`tlIso`, `trIso`). The two transports of the one-hole templates are casts (`Word.transport_isCast`, module
`ThreeFoldBraidCompat.TransportCast`), so each side is a composite of a whiskered cast and a cast (`IsCast.comp`,
`IsCast.whiskerLeft`, `IsCast.whiskerRight`). No modification axiom of `R`, `S`, `ν` and no compositor axiom of `b` is used. -/
theorem tenStrandBraidCompat_natural₇ {X₇ X₇' : B} (f : X₇ ⟶ X₇') :
    ((Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))))))).hom f ◁ (tenStrandBraidCompat X₁ X₂ X₃ X₄ X₅ X₆ X₇' X₈ X₉ X₁₀).hom ≫ ((tenTemplateC2₇ X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀).transport f).hom =
      ((tenTemplateJ₇ X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀).transport f).hom ≫ (tenStrandBraidCompat X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).hom ▷ ((Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))))))).hom f := by
  exact IsCast.ext
    (IsCast.comp (IsCast.whiskerLeft _ (IsCastIso.symm (tsn_isCast_tenStrandBraidCompatChain X₁ X₂ X₃ X₄ X₅ X₆ X₇' X₈ X₉ X₁₀)))
      (Word.transport_isCast f (tenTemplateC2₇ X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀)))
    (IsCast.comp (Word.transport_isCast f (tenTemplateJ₇ X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀))
      (IsCast.whiskerRight (IsCastIso.symm (tsn_isCast_tenStrandBraidCompatChain X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀)) _))

end Hole₇Ten

end Naturality

end BraidedMonoidalBicategory

end Cattrace
