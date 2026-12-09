import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.TenStrandA
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.TenStrandB
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.TenStrandC
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.TenStrandD1
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.TenStrandD2
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.TenStrandE1
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.TenStrandE2
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.TenStrandE3
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.SixStrand
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.Templates
import Cattrace.Bicategory.Monoidal.Weak.Symmetric
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.NaturalSixS5
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.NaturalSixS7
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.NaturalTenS5
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.NaturalTenS3
import Cattrace.Bicategory.Monoidal.Weak.ThreeFoldBraidCompat.NaturalTenS7

/-!
# The braid-coherence cells `Ξ_weak`, `Ξ'_weak` of the weak 3-fold twisting map

DAG node `lem_3_fold_braid_compat_weak`, the WEAK TWIN of `lem_3_fold_braid_compat` (main module of the set
`Weak.ThreeFoldBraidCompat.*`). Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*: the arrows `γ` of
Figures 7.1 and 7.2 (`iterated_traces.tex` lines 1282, 1286), which the paper fixes by source and target only; the weak
rearrangements γ₁_weak, γ₂_weak of `def_3_fold_twisting_gamma1_weak`, `_gamma2_weak` (pieces of `def_3_fold_twisting_map_weak`,
`lem_umbra_square_B_weak`) take their braid-coherence content from the cells here. SETTING: `B` a symmetric monoidal bicategory in
the FULLY WEAK sense of Definitions 6.3 and 6.10 (Stay); the binder is `[SyllepticMonoidalBicategoryStructWeak B]`, all that
the chains use (the braided structure, the hexagon modifications `R`, `S`, the syllepsis `ν`); the symmetric class is an instance.

* `tenStrandBraidCompat_weak X₁ … X₁₀ : (tenWordJ …).eval ≅ (tenWordC2 …).eval`: the node's `Ξ_weak : Π_J ⇒ Π'` (part (i)),
  the inverse of the chain `tenStrandBraidCompatInv_weak = A ≪≫ B ≪≫ C ≪≫ D1 ≪≫ D2 ≪≫ E1 ≪≫ E2 ≪≫ E3` of the eight part modules
  `TenStrandA_weak … E3` — letter for letter the quasistrict chain of `lem_3_fold_braid_compat` steps 4-8 (`hexRVar₁`, `hexSVar₁`,
  `braidNat` at a braiding, `blockInterchange`, the syllepsis exactly four times: `ν_{A,A*}` at `(mA, c1A*)`, `ν_{A,A}` at
  `(e8A, mA)`, `ν_{A,A*}` at `(e8A, ebA*)`, `ν_{A*,A*}` at `(ccA*, ebA*)`; the associators of `B`), with each of its 97
  bookkeeping casts `rebr w₁ w₂` replaced by `E3Cell.eval` of an EXPLICIT genuine (E3) cell `E3Cell w₁ w₂`
  (`def_e3_bookkeeping_cell`; the `Cells*` modules, emitted by the E3 normaliser). EVERY cell is genuine.
* `sixStrandBraidCompat_weak X₅ … X₁₀ : (sixWordJ …).eval ≅ (sixWordC4 …).eval`: the node's `Ξ'_weak` (part (ii)), the inverse of
  `sixStrandBraidCompatInv_weak` (`SixStrand`): `hexSVar₁` three times, `blockInterchange` twice, the syllepsis exactly twice
  (`ν_{A*,A*}` at `(e8A*, ebA*)`, `ν_{A*,A}` at `(e8A*, e8A)`), 13 E3 cells.
* `exists_isIso_tenStrandBraidCompat_weak`, `exists_isIso_sixStrandBraidCompat_weak`: the literal claims.
* The naturality theorems of the node's part (iii), one per slot the gamma twins need, PROVED: each is the modification square
  `IsModif` (`Cattrace.Bicategory.ComponentModification`) of the chain, the `IsModif.trans` pasting of one square per letter — the E3
  cells by `lem_e3_bookkeeping_cell_natural` (P4's `E3Cell.eval_natural`, read back from the template cell by the kernel-checked fill
  identity `e3<p>_<n>_fill<k>` of the reviewed command `kernel_rfl`, `Weak.ThreeFoldBraidCompat.NaturalKernelRfl`), the hexagons by
  `hexSVar₁_isModif`/`hexRVar₁_isModif`, the syllepsis by `syllepsis_naturality`, `braidNat` and the interchanger by the square
  bricks of `Weak.E3CellsNaturalSquares` — in the modules `Weak.ThreeFoldBraidCompat.Natural*` (hand P5): `Ξ_weak` natural in the 1-cell on
  `X₅ = ccA` (`tenStrandBraidCompat_weak_natural`), on `X₃ = mA` (`…_natural₃`), on `X₇ = pA` (`…_natural₇`); `Ξ'_weak` on `X₅`
  (`sixStrandBraidCompat_weak_natural`) and on `X₇` (`…_natural₇`). Stated through the templates of `Templates`
  (`tenTemplateJ_weak`, …, with `…_eq_fill…_weak := rfl`) and `Word.transport` (Syntax, weak-bound by the LATER in-place set).
  NOT CLAIMED: uniqueness of the cells (the quasistrict `Cell.eval_unique`, a cast fact), nor any coherence theorem.

The words `tenWordJ`, `tenWordC2`, `sixWordJ`, `sixWordC4` are those of `lem_3_fold_braid_compat` (`ThreeFoldBraidCompat/Words.lean`,
class-free), used here under the weak struct as `(… ).eval`; the quasistrict head `Cattrace.Bicategory.Monoidal.ThreeFoldBraidCompat`
is not imported (cast kit closure). In a quasistrict `B` the twins agree with `tenStrandBraidCompat`, `sixStrandBraidCompat` as
2-cells (`E3Cell.toCell_eval` + `Cell.eval_unique` at each replaced cast); the quasistrict targets are untouched.

GENERATED by `lean/.sandbox/G4/x1_braid_compat/tools/gen_weak.py` (md5 c74a5bb6; SHEAF G4 hand X1) on 2026-11-14T18:27:20Z, from the step sequences of `dag/generators/three_fold_braid_compat` (gen.py 0e29de64; engine.py e74d1588; gen_ten.py 4e713b49; gen_all.py 5f0b7a49: the quasistrict generator of `lem_3_fold_braid_compat`, imported unchanged; only its `Engine.rebr` emission is replaced) and hand N1's E3 normaliser `lean/.sandbox/G4/e3_normaliser/e3norm` (words.py 43cdb647; cells.py f91b6f66; normaliser.py 301d4292: `e3cell(w₁, w₂)`, each cell type-checked in Python before printing), against `Weak/E3Cells.lean` (md5 5d1919db), `Weak/E3CellsEval.lean` (316fc59b), S16's frozen `ThreeFoldBraidCompat/Syntax.lean` (70467843) and the library's `ThreeFoldBraidCompat/Words.lean` (99e8b054). Piece threshold 110 characters (`X1_PIECE_THRESHOLD`). Regenerate with `python3 -I tools/gen_weak.py <set root>` (byte-identical apart from this date).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

section Assembly

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]
variable (X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B)

/-- The chain `Ξ⁻¹_weak : Π' ≅ Π_J` of the node's part (i) (the quasistrict steps 4-8), the eight parts composed; every cell genuine. -/
noncomputable def tenStrandBraidCompatInv_weak : (tenWordC2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (tenWordJ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  tenStrandBraidCompatA_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatB_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatC_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫
    tenStrandBraidCompatD1_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatD2_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatE1_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫
    tenStrandBraidCompatE2_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ ≪≫ tenStrandBraidCompatE3_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀

/-- DAG node `lem_3_fold_braid_compat_weak`, part (i): the invertible 2-cell `Ξ_weak : Π_J ⇒ Π'` between the two coherence words of the
ten strands of `def_3_fold_twisting_gamma1_weak` (`tenWordJ`, `tenWordC2`, the words of `lem_3_fold_braid_compat`), a definite
composite of GENUINE cells only: `tenStrandBraidCompatInv_weak.symm`. -/
noncomputable def tenStrandBraidCompat_weak : (tenWordJ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (tenWordC2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  (tenStrandBraidCompatInv_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).symm

/-- DAG node `lem_3_fold_braid_compat_weak`, part (ii): the invertible 2-cell `Ξ'_weak : Π'_J ⇒ Π4'` between the two coherence words of
the six strands of `def_3_fold_twisting_gamma2_weak` (`sixWordJ`, `sixWordC4`), `sixStrandBraidCompatInv_weak.symm`; it uses the hexagon
`S` three times, the interchanger twice, the syllepsis exactly twice and 13 genuine (E3) cells. -/
noncomputable def sixStrandBraidCompat_weak : (sixWordJ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ≅ (sixWordC4 X₅ X₆ X₇ X₈ X₉ X₁₀).eval :=
  (sixStrandBraidCompatInv_weak X₅ X₆ X₇ X₈ X₉ X₁₀).symm

/-- The node's literal claim for part (i): an invertible 2-cell `Π_J ⇒ Π'` in a fully weak `B`. -/
theorem exists_isIso_tenStrandBraidCompat_weak :
    ∃ Ξ : (tenWordJ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ⟶ (tenWordC2 X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).eval, IsIso Ξ :=
  ⟨(tenStrandBraidCompat_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).hom, inferInstance⟩

/-- The node's literal claim for part (ii): an invertible 2-cell `Π'_J ⇒ Π4'` in a fully weak `B`. -/
theorem exists_isIso_sixStrandBraidCompat_weak :
    ∃ Ξ' : (sixWordJ X₅ X₆ X₇ X₈ X₉ X₁₀).eval ⟶ (sixWordC4 X₅ X₆ X₇ X₈ X₉ X₁₀).eval, IsIso Ξ' :=
  ⟨(sixStrandBraidCompat_weak X₅ X₆ X₇ X₈ X₉ X₁₀).hom, inferInstance⟩

end Assembly

/-! ### Naturality in the 1-cells carried by the strands (the node's part (iii); the quasistrict step 9)

Each theorem is PROVED as `(IsModif.symm <square of the inverse chain>).eq`: the square of `sixStrandBraidCompatInv_weak` is `xiNatSixS<k>`
(`Weak.ThreeFoldBraidCompat.NaturalSixS<k>`), that of `tenStrandBraidCompatInv_weak` is `xiNatTenS<k>` (`…NaturalTenS<k>`, the pasting of
the eight part squares `xiNat<P>S<k>`), each the `IsModif.trans` of its letters' squares `xiNat<P>S<k>_<i>` (the node's `Natural*` parts,
P5 of the plan of `def_3_fold_twisting_map_weak`), after `lem_e3_bookkeeping_cell_natural`; the docstrings below keep the proofs in words. -/

section Naturality

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategoryStructWeak B]

/-- **`Ξ'_weak` is natural in the 1-cell on the strand X₅** (DAG node `lem_3_fold_braid_compat_weak` (iii), part (ii); the
quasistrict step 9 of `lem_3_fold_braid_compat`, `sixStrandBraidCompat_natural`; the slot: `X₅ = ccA`, the slot of the family `ρ_Z` of `def_3_fold_twisting_gamma1` (the segment of `ccA` before `P`, the left pentagon residue `lem_compare_3_shadows_rearrangement_compat`) and of `σ_Z` of `def_3_fold_twisting_gamma2` (the segment of `ccA` between `E_d`'s insertion point and `M`)): for `f : X₅ ⟶ X₅'`,
placing `f` on the strand before the cell at `X₅'` and transporting it through `Π4'` (`Word.transport`) equals transporting it through
`Π'_J` and placing it after the cell at `X₅`. SOURCE: the arrows `γ` of Figures 7.1 and 7.2 of Campbell–Ponto (`iterated_traces.tex`
lines 1282, 1286; fixed by source and target only), whose weak rearrangements γ₁_weak, γ₂_weak need this naturality in the slot 1-cells
(`lem_umbra_square_B_weak`); the modification axioms of Stay's definitions (`ccb.tex` 1122-1180, 1942-1954).
PROOF (the node's step (iii), replacing the quasistrict `IsCast.ext`, which has no weak form). The claim is a square for the composite
of the letters of the chain `sixStrandBraidCompat_weak`. By `whisker_exchange` and the associators of `B` it is the pasting of one square per letter
(the transport of a composite word is the pasting of its factors' transports, `Word.transport` on `Word.comp`, Syntax.lean), each
square being the naturality of that letter in the 1-cell on the hole strand: for each of the 13 genuine (E3) cells
`E3Cell.eval (e3…)`, `lem_e3_bookkeeping_cell_natural` (every generator's evaluation is natural in the strands: the modification
axioms of π, the pseudonaturality 2-cells of a, a•, b, the tensorator's and unit constraint's naturality, Mathlib's associator and
unitor naturality; the cell written once for the template `E3Cell.fill`); for `hexRVar₁`/`hexSVar₁` (= `hexagonR`/`hexagonS`
conjugated by `assocUnit`/`assocCounit` through `varSrcFirst`/`varSrcLast`, Weak/Braided.lean) the modification axioms
`hexagonR_naturality`/`hexagonS_naturality` of `def_braided_monoidal_bicategory_weak` pasted with the unit/counit modification
axioms of a (`def_pseudonatural_adjoint_equivalence`); for the syllepsis ν the field `syllepsis_naturality`
(`def_sylleptic_monoidal_bicategory_weak`); for `braidNat` at a braiding `b_{(U, b_{Y,Z})}` the 2-cell naturality of `b_{(f,g)}`
(`lem_braiding_naturality_2cell_natural`, `StrongTrans.naturality_naturality`) at the transport of the inner braiding; for
`blockInterchange` the toolkit's `blockInterchange_natural_left/right` (`lem_three_block_s2_cells`); for `tlIso`/`trIso` the
tensorator's naturality (`lem_tensorator_natural`); for `α_`, `λ_`, `ρ_` Mathlib's associator and unitor naturality. Each letter's
square is stated once as a lemma in this slot's template (the hole strand fixed), and the chain's square is the composite of the
per-letter squares in the chain's order, emitted by the generator as it emits the chain (`whisker_exchange`-pasting, one part
module per part of the chain: the node's `Natural*` parts, P5 of `def_3_fold_twisting_map_weak`'s plan). Nothing is claimed about
uniqueness of the cell or any coherence theorem. -/
theorem sixStrandBraidCompat_weak_natural (X₆ X₇ X₈ X₉ X₁₀ : B) {X₅ X₅' : B} (f : X₅ ⟶ X₅') :
    ((Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))).hom f ◁ (sixStrandBraidCompat_weak X₅' X₆ X₇ X₈ X₉ X₁₀).hom ≫ ((sixTemplateC4_weak X₆ X₇ X₈ X₉ X₁₀).transport f).hom =
      ((sixTemplateJ_weak X₆ X₇ X₈ X₉ X₁₀).transport f).hom ≫ (sixStrandBraidCompat_weak X₅ X₆ X₇ X₈ X₉ X₁₀).hom ▷ ((Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))).hom f :=
  (IsModif.symm (xiNatSixS5 X₆ X₇ X₈ X₉ X₁₀ f)).eq

/-- **`Ξ'_weak` is natural in the 1-cell on the strand X₇** (DAG node `lem_3_fold_braid_compat_weak` (iii), part (ii); the
quasistrict step 9 of `lem_3_fold_braid_compat`, `sixStrandBraidCompat_natural₇`; the slot: `X₇ = pA`, the slot of the family `σ_Z` of `def_3_fold_twisting_gamma2` (the segment of `pA` between `P` and the input of `C*_a`)): for `f : X₇ ⟶ X₇'`,
placing `f` on the strand before the cell at `X₇'` and transporting it through `Π4'` (`Word.transport`) equals transporting it through
`Π'_J` and placing it after the cell at `X₇`. SOURCE: the arrows `γ` of Figures 7.1 and 7.2 of Campbell–Ponto (`iterated_traces.tex`
lines 1282, 1286; fixed by source and target only), whose weak rearrangements γ₁_weak, γ₂_weak need this naturality in the slot 1-cells
(`lem_umbra_square_B_weak`); the modification axioms of Stay's definitions (`ccb.tex` 1122-1180, 1942-1954).
PROOF (the node's step (iii), replacing the quasistrict `IsCast.ext`, which has no weak form). The claim is a square for the composite
of the letters of the chain `sixStrandBraidCompat_weak`. By `whisker_exchange` and the associators of `B` it is the pasting of one square per letter
(the transport of a composite word is the pasting of its factors' transports, `Word.transport` on `Word.comp`, Syntax.lean), each
square being the naturality of that letter in the 1-cell on the hole strand: for each of the 13 genuine (E3) cells
`E3Cell.eval (e3…)`, `lem_e3_bookkeeping_cell_natural` (every generator's evaluation is natural in the strands: the modification
axioms of π, the pseudonaturality 2-cells of a, a•, b, the tensorator's and unit constraint's naturality, Mathlib's associator and
unitor naturality; the cell written once for the template `E3Cell.fill`); for `hexRVar₁`/`hexSVar₁` (= `hexagonR`/`hexagonS`
conjugated by `assocUnit`/`assocCounit` through `varSrcFirst`/`varSrcLast`, Weak/Braided.lean) the modification axioms
`hexagonR_naturality`/`hexagonS_naturality` of `def_braided_monoidal_bicategory_weak` pasted with the unit/counit modification
axioms of a (`def_pseudonatural_adjoint_equivalence`); for the syllepsis ν the field `syllepsis_naturality`
(`def_sylleptic_monoidal_bicategory_weak`); for `braidNat` at a braiding `b_{(U, b_{Y,Z})}` the 2-cell naturality of `b_{(f,g)}`
(`lem_braiding_naturality_2cell_natural`, `StrongTrans.naturality_naturality`) at the transport of the inner braiding; for
`blockInterchange` the toolkit's `blockInterchange_natural_left/right` (`lem_three_block_s2_cells`); for `tlIso`/`trIso` the
tensorator's naturality (`lem_tensorator_natural`); for `α_`, `λ_`, `ρ_` Mathlib's associator and unitor naturality. Each letter's
square is stated once as a lemma in this slot's template (the hole strand fixed), and the chain's square is the composite of the
per-letter squares in the chain's order, emitted by the generator as it emits the chain (`whisker_exchange`-pasting, one part
module per part of the chain: the node's `Natural*` parts, P5 of `def_3_fold_twisting_map_weak`'s plan). Nothing is claimed about
uniqueness of the cell or any coherence theorem. -/
theorem sixStrandBraidCompat_weak_natural₇ (X₅ X₆ X₈ X₉ X₁₀ : B) {X₇ X₇' : B} (f : X₇ ⟶ X₇') :
    ((Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))).hom f ◁ (sixStrandBraidCompat_weak X₅ X₆ X₇' X₈ X₉ X₁₀).hom ≫ ((sixTemplateC4₇_weak X₅ X₆ X₈ X₉ X₁₀).transport f).hom =
      ((sixTemplateJ₇_weak X₅ X₆ X₈ X₉ X₁₀).transport f).hom ≫ (sixStrandBraidCompat_weak X₅ X₆ X₇ X₈ X₉ X₁₀).hom ▷ ((Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₈)) (Obj.atom (some X₁₀)))))))).hom f :=
  (IsModif.symm (xiNatSixS7 X₅ X₆ X₈ X₉ X₁₀ f)).eq

/-- **`Ξ_weak` is natural in the 1-cell on the strand X₅** (DAG node `lem_3_fold_braid_compat_weak` (iii), part (i); the
quasistrict step 9 of `lem_3_fold_braid_compat`, `tenStrandBraidCompat_natural`; the slot: `X₅ = ccA`, the slot of the family `ρ_Z` of `def_3_fold_twisting_gamma1` (the segment of `ccA` before `P`, the left pentagon residue `lem_compare_3_shadows_rearrangement_compat`) and of `σ_Z` of `def_3_fold_twisting_gamma2` (the segment of `ccA` between `E_d`'s insertion point and `M`)): for `f : X₅ ⟶ X₅'`,
placing `f` on the strand before the cell at `X₅'` and transporting it through `Π'` (`Word.transport`) equals transporting it through
`Π_J` and placing it after the cell at `X₅`. SOURCE: the arrows `γ` of Figures 7.1 and 7.2 of Campbell–Ponto (`iterated_traces.tex`
lines 1282, 1286; fixed by source and target only), whose weak rearrangements γ₁_weak, γ₂_weak need this naturality in the slot 1-cells
(`lem_umbra_square_B_weak`); the modification axioms of Stay's definitions (`ccb.tex` 1122-1180, 1942-1954).
PROOF (the node's step (iii), replacing the quasistrict `IsCast.ext`, which has no weak form). The claim is a square for the composite
of the letters of the chain `tenStrandBraidCompat_weak`. By `whisker_exchange` and the associators of `B` it is the pasting of one square per letter
(the transport of a composite word is the pasting of its factors' transports, `Word.transport` on `Word.comp`, Syntax.lean), each
square being the naturality of that letter in the 1-cell on the hole strand: for each of the 97 genuine (E3) cells
`E3Cell.eval (e3…)`, `lem_e3_bookkeeping_cell_natural` (every generator's evaluation is natural in the strands: the modification
axioms of π, the pseudonaturality 2-cells of a, a•, b, the tensorator's and unit constraint's naturality, Mathlib's associator and
unitor naturality; the cell written once for the template `E3Cell.fill`); for `hexRVar₁`/`hexSVar₁` (= `hexagonR`/`hexagonS`
conjugated by `assocUnit`/`assocCounit` through `varSrcFirst`/`varSrcLast`, Weak/Braided.lean) the modification axioms
`hexagonR_naturality`/`hexagonS_naturality` of `def_braided_monoidal_bicategory_weak` pasted with the unit/counit modification
axioms of a (`def_pseudonatural_adjoint_equivalence`); for the syllepsis ν the field `syllepsis_naturality`
(`def_sylleptic_monoidal_bicategory_weak`); for `braidNat` at a braiding `b_{(U, b_{Y,Z})}` the 2-cell naturality of `b_{(f,g)}`
(`lem_braiding_naturality_2cell_natural`, `StrongTrans.naturality_naturality`) at the transport of the inner braiding; for
`blockInterchange` the toolkit's `blockInterchange_natural_left/right` (`lem_three_block_s2_cells`); for `tlIso`/`trIso` the
tensorator's naturality (`lem_tensorator_natural`); for `α_`, `λ_`, `ρ_` Mathlib's associator and unitor naturality. Each letter's
square is stated once as a lemma in this slot's template (the hole strand fixed), and the chain's square is the composite of the
per-letter squares in the chain's order, emitted by the generator as it emits the chain (`whisker_exchange`-pasting, one part
module per part of the chain: the node's `Natural*` parts, P5 of `def_3_fold_twisting_map_weak`'s plan). Nothing is claimed about
uniqueness of the cell or any coherence theorem. -/
theorem tenStrandBraidCompat_weak_natural (X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ : B) {X₅ X₅' : B} (f : X₅ ⟶ X₅') :
    ((Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))))))).hom f ◁ (tenStrandBraidCompat_weak X₁ X₂ X₃ X₄ X₅' X₆ X₇ X₈ X₉ X₁₀).hom ≫ ((tenTemplateC2_weak X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀).transport f).hom =
      ((tenTemplateJ_weak X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀).transport f).hom ≫ (tenStrandBraidCompat_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).hom ▷ ((Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))))))).hom f :=
  (IsModif.symm (xiNatTenS5 X₁ X₂ X₃ X₄ X₆ X₇ X₈ X₉ X₁₀ f)).eq

/-- **`Ξ_weak` is natural in the 1-cell on the strand X₃** (DAG node `lem_3_fold_braid_compat_weak` (iii), part (i); the
quasistrict step 9 of `lem_3_fold_braid_compat`, `tenStrandBraidCompat_natural₃`; the slot: `X₃ = mA`, the slot of the family `ρ'_Z` of `def_3_fold_twisting_gamma1` (the segment of `mA` between `M` and `(E*_b, C*_a)`, the right pentagon residue `lem_compare_3_shadows_rearrangement_compat_right`)): for `f : X₃ ⟶ X₃'`,
placing `f` on the strand before the cell at `X₃'` and transporting it through `Π'` (`Word.transport`) equals transporting it through
`Π_J` and placing it after the cell at `X₃`. SOURCE: the arrows `γ` of Figures 7.1 and 7.2 of Campbell–Ponto (`iterated_traces.tex`
lines 1282, 1286; fixed by source and target only), whose weak rearrangements γ₁_weak, γ₂_weak need this naturality in the slot 1-cells
(`lem_umbra_square_B_weak`); the modification axioms of Stay's definitions (`ccb.tex` 1122-1180, 1942-1954).
PROOF (the node's step (iii), replacing the quasistrict `IsCast.ext`, which has no weak form). The claim is a square for the composite
of the letters of the chain `tenStrandBraidCompat_weak`. By `whisker_exchange` and the associators of `B` it is the pasting of one square per letter
(the transport of a composite word is the pasting of its factors' transports, `Word.transport` on `Word.comp`, Syntax.lean), each
square being the naturality of that letter in the 1-cell on the hole strand: for each of the 97 genuine (E3) cells
`E3Cell.eval (e3…)`, `lem_e3_bookkeeping_cell_natural` (every generator's evaluation is natural in the strands: the modification
axioms of π, the pseudonaturality 2-cells of a, a•, b, the tensorator's and unit constraint's naturality, Mathlib's associator and
unitor naturality; the cell written once for the template `E3Cell.fill`); for `hexRVar₁`/`hexSVar₁` (= `hexagonR`/`hexagonS`
conjugated by `assocUnit`/`assocCounit` through `varSrcFirst`/`varSrcLast`, Weak/Braided.lean) the modification axioms
`hexagonR_naturality`/`hexagonS_naturality` of `def_braided_monoidal_bicategory_weak` pasted with the unit/counit modification
axioms of a (`def_pseudonatural_adjoint_equivalence`); for the syllepsis ν the field `syllepsis_naturality`
(`def_sylleptic_monoidal_bicategory_weak`); for `braidNat` at a braiding `b_{(U, b_{Y,Z})}` the 2-cell naturality of `b_{(f,g)}`
(`lem_braiding_naturality_2cell_natural`, `StrongTrans.naturality_naturality`) at the transport of the inner braiding; for
`blockInterchange` the toolkit's `blockInterchange_natural_left/right` (`lem_three_block_s2_cells`); for `tlIso`/`trIso` the
tensorator's naturality (`lem_tensorator_natural`); for `α_`, `λ_`, `ρ_` Mathlib's associator and unitor naturality. Each letter's
square is stated once as a lemma in this slot's template (the hole strand fixed), and the chain's square is the composite of the
per-letter squares in the chain's order, emitted by the generator as it emits the chain (`whisker_exchange`-pasting, one part
module per part of the chain: the node's `Natural*` parts, P5 of `def_3_fold_twisting_map_weak`'s plan). Nothing is claimed about
uniqueness of the cell or any coherence theorem. -/
theorem tenStrandBraidCompat_weak_natural₃ (X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ : B) {X₃ X₃' : B} (f : X₃ ⟶ X₃') :
    ((Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))))))).hom f ◁ (tenStrandBraidCompat_weak X₁ X₂ X₃' X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).hom ≫ ((tenTemplateC2₃_weak X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).transport f).hom =
      ((tenTemplateJ₃_weak X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).transport f).hom ≫ (tenStrandBraidCompat_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).hom ▷ ((Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (some X₇)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.atom (some X₄)))))))))))).hom f :=
  (IsModif.symm (xiNatTenS3 X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀ f)).eq

/-- **`Ξ_weak` is natural in the 1-cell on the strand X₇** (DAG node `lem_3_fold_braid_compat_weak` (iii), part (i); the
quasistrict step 9 of `lem_3_fold_braid_compat`, `tenStrandBraidCompat_natural₇`; the slot: `X₇ = pA`, the slot of the family `σ_Z` of `def_3_fold_twisting_gamma2` (the segment of `pA` between `P` and the input of `C*_a`)): for `f : X₇ ⟶ X₇'`,
placing `f` on the strand before the cell at `X₇'` and transporting it through `Π'` (`Word.transport`) equals transporting it through
`Π_J` and placing it after the cell at `X₇`. SOURCE: the arrows `γ` of Figures 7.1 and 7.2 of Campbell–Ponto (`iterated_traces.tex`
lines 1282, 1286; fixed by source and target only), whose weak rearrangements γ₁_weak, γ₂_weak need this naturality in the slot 1-cells
(`lem_umbra_square_B_weak`); the modification axioms of Stay's definitions (`ccb.tex` 1122-1180, 1942-1954).
PROOF (the node's step (iii), replacing the quasistrict `IsCast.ext`, which has no weak form). The claim is a square for the composite
of the letters of the chain `tenStrandBraidCompat_weak`. By `whisker_exchange` and the associators of `B` it is the pasting of one square per letter
(the transport of a composite word is the pasting of its factors' transports, `Word.transport` on `Word.comp`, Syntax.lean), each
square being the naturality of that letter in the 1-cell on the hole strand: for each of the 97 genuine (E3) cells
`E3Cell.eval (e3…)`, `lem_e3_bookkeeping_cell_natural` (every generator's evaluation is natural in the strands: the modification
axioms of π, the pseudonaturality 2-cells of a, a•, b, the tensorator's and unit constraint's naturality, Mathlib's associator and
unitor naturality; the cell written once for the template `E3Cell.fill`); for `hexRVar₁`/`hexSVar₁` (= `hexagonR`/`hexagonS`
conjugated by `assocUnit`/`assocCounit` through `varSrcFirst`/`varSrcLast`, Weak/Braided.lean) the modification axioms
`hexagonR_naturality`/`hexagonS_naturality` of `def_braided_monoidal_bicategory_weak` pasted with the unit/counit modification
axioms of a (`def_pseudonatural_adjoint_equivalence`); for the syllepsis ν the field `syllepsis_naturality`
(`def_sylleptic_monoidal_bicategory_weak`); for `braidNat` at a braiding `b_{(U, b_{Y,Z})}` the 2-cell naturality of `b_{(f,g)}`
(`lem_braiding_naturality_2cell_natural`, `StrongTrans.naturality_naturality`) at the transport of the inner braiding; for
`blockInterchange` the toolkit's `blockInterchange_natural_left/right` (`lem_three_block_s2_cells`); for `tlIso`/`trIso` the
tensorator's naturality (`lem_tensorator_natural`); for `α_`, `λ_`, `ρ_` Mathlib's associator and unitor naturality. Each letter's
square is stated once as a lemma in this slot's template (the hole strand fixed), and the chain's square is the composite of the
per-letter squares in the chain's order, emitted by the generator as it emits the chain (`whisker_exchange`-pasting, one part
module per part of the chain: the node's `Natural*` parts, P5 of `def_3_fold_twisting_map_weak`'s plan). Nothing is claimed about
uniqueness of the cell or any coherence theorem. -/
theorem tenStrandBraidCompat_weak_natural₇ (X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ : B) {X₇ X₇' : B} (f : X₇ ⟶ X₇') :
    ((Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.tensor (Obj.atom (some X₄)) (Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₉)) (Obj.atom (some X₁₀)))))))))))).hom f ◁ (tenStrandBraidCompat_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇' X₈ X₉ X₁₀).hom ≫ ((tenTemplateC2₇_weak X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀).transport f).hom =
      ((tenTemplateJ₇_weak X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀).transport f).hom ≫ (tenStrandBraidCompat_weak X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ X₁₀).hom ▷ ((Obj.tensor (Obj.atom (some X₅)) (Obj.tensor (Obj.atom (some X₆)) (Obj.tensor (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some X₈)) (Obj.tensor (Obj.atom (some X₁)) (Obj.tensor (Obj.atom (some X₉)) (Obj.tensor (Obj.atom (some X₁₀)) (Obj.tensor (Obj.atom (some X₂)) (Obj.tensor (Obj.atom (some X₃)) (Obj.atom (some X₄)))))))))))).hom f :=
  (IsModif.symm (xiNatTenS7 X₁ X₂ X₃ X₄ X₅ X₆ X₈ X₉ X₁₀ f)).eq

end Naturality

end BraidedMonoidalBicategory

end Cattrace
