import Cattrace.DoubleCategory.Prod
import Cattrace.DoubleCategory.Companion
import Cattrace.DoubleCategory.Fibrant

/-!
# Companions and conjoints in a product double category

DAG node `lem_double_category_prod_companion`: companions in `D × E` are pairs of companions. Shulman,
*Constructing symmetric monoidal bicategories*
(`literature/shulman-constructing-symmetric-monoidal-bicategories/src/smbicat.tex`), asserts it in one
clause inside the proof of Lemma 3.17 (lines 991-992: "a companion in `D × D` is simply a pair of
companions in `D`"); the componentwise verification is written out here, over the product double
category `Cattrace.DoubleCategory.prod` of `Cattrace.DoubleCategory.Prod` (node
`def_double_category_prod`, whose record (P2) this node replaces).

For a vertical 1-morphism `g : P ⟶ Q` of `D × E` (so `g = (g.1, g.2)` with `g.1 : P.1 ⟶ Q.1` in `D`,
`g.2 : P.2 ⟶ Q.2` in `E`, Mathlib's product category):

* (1) `Companion.prod c c'`: from companions `c` of `g.1` and `c'` of `g.2`, the companion of `g` with
  1-cell `(c.hat, c'.hat)` and squares `(c.ε, c'.ε)`, `(c.η, c'.η)`. Its equations (C1), (C2) are the
  named theorems `Companion.prod_vcomp_eq`, `Companion.prod_hcomp_eq`: every operation of `D × E` is
  componentwise, so each is the pair (`Prod.ext`) of the equations of `c` and `c'`, the boundary
  witnesses of `vcomp` agreeing by proof irrelevance, and the unitors of `D × E` being the pairs
  `GlobularIso.prod` of those of `D` and `E`.
* (2) Conversely `Companion.fst d`, `Companion.snd d`: the components of a companion `d` of `g` are
  companions of `g.1` and `g.2` (its 1-cell and squares are pairs; the equations by `congrArg Prod.fst`,
  `Prod.snd`), and `d` is the pair of its components (`Companion.prod_fst_snd`, by `rfl`): every
  companion of `g` is of the form (1).
* (3) `Conjoint.prod`, `Conjoint.fst`, `Conjoint.snd` likewise (`(D × E)^{h·op} = D^{h·op} × E^{h·op}`,
  the conjoint being stated directly in `Cattrace.DoubleCategory.Companion`), and the instance
  `Fibrant.prod : Fibrant (D₀ × E₀)` when `D` and `E` are fibrant (`Cattrace.DoubleCategory.Fibrant`,
  node `def_fibrant_double_category`): the chosen companion and conjoint of `g` are the pairs of the
  chosen ones of `g.1` and `g.2` (`Fibrant.companion_prod`, `Fibrant.hat_prod`, ... by `rfl`).

The special case the users need (`shulman_symmetric_3_17`, `3_19`, `lem_theta_tensorator`,
`shulman_symmetric_5_1`) is `g = (f, f')` for `f : A ⟶ B` in `D` and `f' : A' ⟶ B'` in `E`: then
`g.1` is `f` and `g.2` is `f'` by `rfl`, so `Companion.prod c c' : Companion (f, f')` for
`c : Companion f`, `c' : Companion f'`, with hat `(c.hat, c'.hat)`.

Conventions are those of `Cattrace.DoubleCategory.Basic` and `Prod`: on the product every square is a
pair and every operation the pair of the componentwise operations, by `rfl`.
-/

universe w₁ v₁' v₁ u₁ w₂ v₂' v₂ u₂

open CategoryTheory

namespace Cattrace.DoubleCategory

open DoubleCategoryStruct

variable {D₀ : Type u₁} [Category.{v₁} D₀] [DoubleCategory.{w₁, v₁'} D₀]
  {E₀ : Type u₂} [Category.{v₂} E₀] [DoubleCategory.{w₂, v₂'} E₀]

variable {P Q : D₀ × E₀} {g : P ⟶ Q}

namespace Companion

section Prod

variable (c : Companion g.1) (c' : Companion g.2)

/-- (C1) for the pair of two companions: `(η, η')` then `(ε, ε') = (η` then `ε, η'` then `ε') = (U_{g.1},
U_{g.2}) = U_g`, the pair of the equations (C1) of `c` and `c'` (the vertical composite of `D × E` is
componentwise, with the boundary witnesses projected; Shulman line 991). -/
theorem prod_vcomp_eq :
    vcomp (D₀ := D₀ × E₀) ((c.η, c'.η) : Sq (𝟙 P) g (unit P) (c.hat, c'.hat))
        ((c.ε, c'.ε) : Sq g (𝟙 Q) (c.hat, c'.hat) (unit Q))
        (Category.id_comp g) (Category.comp_id g) = unitSq g :=
  Prod.ext c.vcomp_eq c'.vcomp_eq

/-- (C2) for the pair of two companions: `(η, η') ⊙ₘ (ε, ε') = (η ⊙ₘ ε, η' ⊙ₘ ε') = (l` then `r⁻¹,
l'` then `r'⁻¹) = l_{(f̂, f̂')}` then `r_{(f̂, f̂')}⁻¹`, the pair of the equations (C2) of `c` and `c'` (the
horizontal composite of `D × E` is componentwise and its unitors are the pairs `GlobularIso.prod` of
those of `D` and `E`). -/
theorem prod_hcomp_eq :
    hcompSq (D₀ := D₀ × E₀) ((c.η, c'.η) : Sq (𝟙 P) g (unit P) (c.hat, c'.hat))
        ((c.ε, c'.ε) : Sq g (𝟙 Q) (c.hat, c'.hat) (unit Q)) =
      gcomp (leftUnitor (D₀ := D₀ × E₀) (A := P) (B := Q) (c.hat, c'.hat)).hom
        (rightUnitor (D₀ := D₀ × E₀) (A := P) (B := Q) (c.hat, c'.hat)).inv :=
  Prod.ext c.hcomp_eq c'.hcomp_eq

/-- (1) The pair `(c, c')` of a companion `c` of `g.1` in `D` and a companion `c'` of `g.2` in `E` is a
companion of `g = (g.1, g.2)` in `D × E`: 1-cell `(f̂, f̂')`, squares `(ε, ε')` and `(η, η')` (Shulman,
proof of Lemma 3.17, line 991: "a companion in `D × D` is simply a pair of companions in `D`"). The
equations are `Companion.prod_vcomp_eq` and `Companion.prod_hcomp_eq`. For `g = (f, f')` this is a
`Companion (f, f')` from a `Companion f` and a `Companion f'`. -/
def prod : Companion g where
  hat := (c.hat, c'.hat)
  ε := (c.ε, c'.ε)
  η := (c.η, c'.η)
  vcomp_eq := prod_vcomp_eq c c'
  hcomp_eq := prod_hcomp_eq c c'

@[simp] theorem prod_hat : (c.prod c').hat = (c.hat, c'.hat) := rfl
@[simp] theorem prod_ε : (c.prod c').ε = (c.ε, c'.ε) := rfl
@[simp] theorem prod_η : (c.prod c').η = (c.η, c'.η) := rfl

end Prod

section Components

variable (d : Companion g)

/-- (2) The first component of a companion `d` of `g` in `D × E` is a companion of `g.1` in `D`: its
1-cell and squares are the first components of those of `d`, its equations the first components of
(C1), (C2) for `d` (`congrArg Prod.fst`). -/
def fst : Companion g.1 where
  hat := d.hat.1
  ε := d.ε.1
  η := d.η.1
  vcomp_eq := congrArg Prod.fst d.vcomp_eq
  hcomp_eq := congrArg Prod.fst d.hcomp_eq

/-- (2) The second component of a companion `d` of `g` in `D × E` is a companion of `g.2` in `E`. -/
def snd : Companion g.2 where
  hat := d.hat.2
  ε := d.ε.2
  η := d.η.2
  vcomp_eq := congrArg Prod.snd d.vcomp_eq
  hcomp_eq := congrArg Prod.snd d.hcomp_eq

@[simp] theorem fst_hat : d.fst.hat = d.hat.1 := rfl
@[simp] theorem fst_ε : d.fst.ε = d.ε.1 := rfl
@[simp] theorem fst_η : d.fst.η = d.η.1 := rfl
@[simp] theorem snd_hat : d.snd.hat = d.hat.2 := rfl
@[simp] theorem snd_ε : d.snd.ε = d.ε.2 := rfl
@[simp] theorem snd_η : d.snd.η = d.η.2 := rfl

/-- (2) Every companion of `g` in `D × E` is the pair of its components: the converse of (1). -/
theorem prod_fst_snd : d.fst.prod d.snd = d := rfl

end Components

@[simp] theorem fst_prod (c : Companion g.1) (c' : Companion g.2) : (c.prod c').fst = c := rfl
@[simp] theorem snd_prod (c : Companion g.1) (c' : Companion g.2) : (c.prod c').snd = c' := rfl

end Companion

namespace Conjoint

section Prod

variable (c : Conjoint g.1) (c' : Conjoint g.2)

/-- (C1') for the pair of two conjoints: `(η', η'')` then `(ε', ε'') = U_g`, the pair of the equations
(C1') of `c` and `c'`. -/
theorem prod_vcomp_eq :
    vcomp (D₀ := D₀ × E₀) ((c.η', c'.η') : Sq g (𝟙 P) (unit P) (c.check, c'.check))
        ((c.ε', c'.ε') : Sq (𝟙 Q) g (c.check, c'.check) (unit Q))
        (Category.comp_id g) (Category.id_comp g) = unitSq g :=
  Prod.ext c.vcomp_eq c'.vcomp_eq

/-- (C2') for the pair of two conjoints: `(ε', ε'') ⊙ₘ (η', η'') = r_{(f̌, f̌')}` then `l_{(f̌, f̌')}⁻¹`, the
pair of the equations (C2') of `c` and `c'`. -/
theorem prod_hcomp_eq :
    hcompSq (D₀ := D₀ × E₀) ((c.ε', c'.ε') : Sq (𝟙 Q) g (c.check, c'.check) (unit Q))
        ((c.η', c'.η') : Sq g (𝟙 P) (unit P) (c.check, c'.check)) =
      gcomp (rightUnitor (D₀ := D₀ × E₀) (A := Q) (B := P) (c.check, c'.check)).hom
        (leftUnitor (D₀ := D₀ × E₀) (A := Q) (B := P) (c.check, c'.check)).inv :=
  Prod.ext c.hcomp_eq c'.hcomp_eq

/-- (3) The pair of a conjoint `c` of `g.1` in `D` and a conjoint `c'` of `g.2` in `E` is a conjoint of
`g` in `D × E` (the companion statement in `(D × E)^{h·op} = D^{h·op} × E^{h·op}`): 1-cell `(f̌, f̌')`,
squares `(ε', ε'')`, `(η', η'')`. The equations are `Conjoint.prod_vcomp_eq`, `Conjoint.prod_hcomp_eq`. -/
def prod : Conjoint g where
  check := (c.check, c'.check)
  ε' := (c.ε', c'.ε')
  η' := (c.η', c'.η')
  vcomp_eq := prod_vcomp_eq c c'
  hcomp_eq := prod_hcomp_eq c c'

@[simp] theorem prod_check : (c.prod c').check = (c.check, c'.check) := rfl
@[simp] theorem prod_ε' : (c.prod c').ε' = (c.ε', c'.ε') := rfl
@[simp] theorem prod_η' : (c.prod c').η' = (c.η', c'.η') := rfl

end Prod

section Components

variable (d : Conjoint g)

/-- (3) The first component of a conjoint `d` of `g` in `D × E` is a conjoint of `g.1` in `D`. -/
def fst : Conjoint g.1 where
  check := d.check.1
  ε' := d.ε'.1
  η' := d.η'.1
  vcomp_eq := congrArg Prod.fst d.vcomp_eq
  hcomp_eq := congrArg Prod.fst d.hcomp_eq

/-- (3) The second component of a conjoint `d` of `g` in `D × E` is a conjoint of `g.2` in `E`. -/
def snd : Conjoint g.2 where
  check := d.check.2
  ε' := d.ε'.2
  η' := d.η'.2
  vcomp_eq := congrArg Prod.snd d.vcomp_eq
  hcomp_eq := congrArg Prod.snd d.hcomp_eq

@[simp] theorem fst_check : d.fst.check = d.check.1 := rfl
@[simp] theorem fst_ε' : d.fst.ε' = d.ε'.1 := rfl
@[simp] theorem fst_η' : d.fst.η' = d.η'.1 := rfl
@[simp] theorem snd_check : d.snd.check = d.check.2 := rfl
@[simp] theorem snd_ε' : d.snd.ε' = d.ε'.2 := rfl
@[simp] theorem snd_η' : d.snd.η' = d.η'.2 := rfl

/-- (3) Every conjoint of `g` in `D × E` is the pair of its components. -/
theorem prod_fst_snd : d.fst.prod d.snd = d := rfl

end Components

@[simp] theorem fst_prod (c : Conjoint g.1) (c' : Conjoint g.2) : (c.prod c').fst = c := rfl
@[simp] theorem snd_prod (c : Conjoint g.1) (c' : Conjoint g.2) : (c.prod c').snd = c' := rfl

end Conjoint

/-! ### Fibrancy of the product -/

namespace Fibrant

variable [Fibrant.{w₁, v₁', v₁, u₁} D₀] [Fibrant.{w₂, v₂', v₂, u₂} E₀]

/-- (3) The product `D × E` of two fibrant double categories with chosen companions and conjoints is
fibrant (Shulman, Definition 3.4, through line 991): the chosen companion of `g = (g.1, g.2)` is the pair
`Companion.prod` of the chosen companions of `g.1` and `g.2`, and its chosen conjoint the pair
`Conjoint.prod` of the chosen conjoints. -/
instance prod : Fibrant (D₀ × E₀) where
  companion g := (Fibrant.companion g.1).prod (Fibrant.companion g.2)
  conjoint g := (Fibrant.conjoint g.1).prod (Fibrant.conjoint g.2)

variable (g)

/-- The chosen companion of `g` in `D × E` is the pair of the chosen companions of its components. -/
theorem companion_prod :
    Fibrant.companion g = (Fibrant.companion g.1).prod (Fibrant.companion g.2) := rfl

/-- The chosen conjoint of `g` in `D × E` is the pair of the chosen conjoints of its components. -/
theorem conjoint_prod :
    Fibrant.conjoint g = (Fibrant.conjoint g.1).prod (Fibrant.conjoint g.2) := rfl

@[simp] theorem hat_prod : hat g = (hat g.1, hat g.2) := rfl
@[simp] theorem check_prod : check g = (check g.1, check g.2) := rfl
@[simp] theorem hatEps_prod : hatEps g = (hatEps g.1, hatEps g.2) := rfl
@[simp] theorem hatEta_prod : hatEta g = (hatEta g.1, hatEta g.2) := rfl
@[simp] theorem checkEps_prod : checkEps g = (checkEps g.1, checkEps g.2) := rfl
@[simp] theorem checkEta_prod : checkEta g = (checkEta g.1, checkEta g.2) := rfl

end Fibrant

end Cattrace.DoubleCategory
