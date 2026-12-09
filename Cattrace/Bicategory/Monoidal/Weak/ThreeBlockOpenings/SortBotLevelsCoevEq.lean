import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConv
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCore

/-!
# The nested-coevaluation identity of the sort_bot levels lemma (G1): the statement

DAG node `lem_three_block_openings_sort_bot_levels` (G2), part G1 of hand bc's plan in the cut of 2026-11-14 (G1 = the coevaluation
level + N's box move): the left side `nestedCoevLHS` of `SortBotLevelsCoevGen` (the bottom route's extraction of `C'_S` first, at the
strand `R'`, then the front `F3 = N ⊙ L•_P ⊙ (C'_P ⊗ U_P)` of the composite box past the `S`-closing, then the extraction of `C'_P` inside the
slot `(−) ⊗ C'_R` at the strand `S'`) equals the canonical route's `coevPGen ≪≫ coevSGen ≪≫ boxNGen` (the extraction of `C'_P` first at the
strand `R'`, then that of `C'_S` and the box move of `N` inside the slot `U_{P⊗P'} ⊗ (−)`) followed by bc's structural conversion
`nestedCoevConv` (`SortBotLevelsConv`: the `P`-closing split, the slot→carried reading of the `S`-closing at `Bx = P ⊗ P'`, and the
renesting of the prefix, the coevaluations and the boxes). Over `[MonoidalBicategoryWeak B]` with free letters; the instance on the
route's cells is by the `rfl` bridges of `SortBotLevelsCoev`. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`iterated_traces.tex` l. 1111, "all regions commute by the naturality of the monoidal symmetry map and the unit maps").
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R ⊗ R') (cS : unitObj B ⟶ S ⊗ S') (cP : unitObj B ⟶ P ⊗ P')
  (eS : S' ⊗ S ⟶ unitObj B) (eP : P' ⊗ P ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : P ⊗ R' ⟶ V)

/-- **G1, the nested-coevaluation identity.** Both sides are parallel composites of constraint 2-cells (the pseudonaturality
cells of `L•`, `R`, `a`, `a•`, the tensorators and unit constraints of `⊗`, Stay's `λ` for `L•` = `lunitInvTensor`, the pentagonator, `ρ`)
on the free 1-cells `cR, cS, cP, eS, eP, M, N, tail`, so by the coherence theorem for monoidal bicategories (Gurski) they agree; the proof
below is by hand, in four steps.
(1) `coevPGen` is the generic extraction `coevExtract cR cP F` at the composite `F = M ⊙ T_S ⊙ N` taken as one box (MS's composite laws
`k2Gen_comp_hom`, `k3Gen_comp_hom`, `k8Gen_comp_hom` at the seven factors), and `coevExtract cR cP F` equals the PREFIX extraction
`pext (cR ⊙ (F ⊗ 1)) cP = lunitInvTensor P R' ; L•-nat (cR ⊙ (F ⊗ 1)) ; k6Gen cP P R' ; blockInterchange cP (cR ⊙ (F ⊗ 1))` up to the
tensorator bookkeeping `tensorLeftComp⁻¹ ; blockUnitMerge cP cR`: the two coherence facts are that `lunitInvTensor` is natural in its
unitored object (the modification axiom of Stay's `λ`, `lunitAssocInv_block_isModif`, with the counit of `L`) and that the
`a•`-naturality at `(C ⊗ U) ⊙ (U ⊗ f)` in its two factorizations agree (`assocInvNat` at a composite of `B × B × B`, the unit constraints).
(2) `coevSGen ≪≫ boxNGen` (minus the merge of the `P`-closing, which `nestedCoevConv` splits again) is the slot lift `U_{P⊗P'} ⊗ θ` of
`θ := coevExtract cR cS M ; k9Gen..k12Gen at N ; unitBlockMerge (N ⊗ 1_{S'}) (M ⊗ 1)` (the `S`-closing merges cancelling) — `pext` is natural in
its prefix (naturality of `L•`'s cell and of the interchange in their 1-cell), so `pext (cR ⊙ (F ⊗ 1)) ; (U ⊗ θ) = θ ; pext Φ'` with
`Φ' = L•_I ⊙ (cS ⊗ cR) ⊙ ((N ⊗ 1_{S'}) ⊗ (M ⊗ 1)) ⊙ a•_{P⊗S',S,R'} ⊙ (cl_P ⊗ 1)`: the right side is `θ ; pext Φ' ; blockInterchange⁻¹ ;
blockUnitMerge ; nestedCoevConv`.
(3) The left side is `θ` as well (its `blockInterchange` at `F3` splits at the three factors, `blockInterchange_comp_hom`, and the piece at
`N ⊗ 1_{S'}` commutes back past the box moves of `L•_P`, `C'_P ⊗ U_P` on disjoint factors) followed by the box moves of `L•_P` and `C'_P ⊗ U_P`,
the interchange with `M ⊗ 1`, the slot entry, `coevExtract cS cP N` in the slot (= `pext (cS ⊙ (N ⊗ 1_{S'})) cP` at the strand `S'`), the
distribution and the final interchange and merge.
(4) What remains is the compatibility of the prefix extraction with the carried `S`-structure: `pext` of the unit `L•_P` and of the block
`C'_P ⊗ U_P` through `cl_P ⊗ 1`, `a•`, `U ⊗ (M ⊗ 1)` at the strand `R'` (by the naturality of `L•` and of the interchange) equals the `S`-structure
passing them (`k9Gen`–`k12Gen` at `L•_P`, `C'_P ⊗ U_P`, the interchange) followed by their extraction inside the slot at the strand `S'`,
up to bc's slot→carried conversion: factor by factor, the modification axioms of `ρ` (`rightTwoUnitor_isModif` at `(C'_P, U_P)`: the
right unitor against the interchange), of `π` (`pentagonator_isModif` at `(C'_P, U_P, U_{S'}, U_S)`: `a`/`a•`-naturality against the
pentagonator), of Stay's `λ` in its strand (`lunitAssocInv_isModif` along `E'_S`, `M ⊗ 1`) and in its object (unit_IYZW for `λ` against `a`,
`a•`; and `λ_{P,I}` against `ρ_{I,P}` for the right unitor `R_P`), each closed by the coherence of `⊙`. -/
theorem nestedCoevLHS_eq :
    nestedCoevLHS cR cS cP eS eP M N tail =
      coevPGen cR cS cP eS eP M N tail ≪≫ coevSGen cR cS cP eS eP M N tail ≪≫ boxNGen cR cS cP eS eP M N tail ≪≫
        nestedCoevConv cR cS cP eS eP M N tail := by
  rw [nestedCoevRHS_eq, nestedCoevLHS_split, remainderGen_eq_core, sLevelGen_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, Category.id_comp]
  bicategory

end Cattrace.MonoidalBicategory
