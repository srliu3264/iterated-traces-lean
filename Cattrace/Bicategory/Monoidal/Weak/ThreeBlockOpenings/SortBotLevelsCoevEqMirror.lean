import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConvMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevCoreMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevEq

/-!
# MIRROR — The nested-coevaluation identity of the sort_bot levels lemma (G1): the statement

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevEq` (ffc2b907), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; (E) the core glue of `leftComposite_closed_core`'s coev half, part `Eq`, on the upper side).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels` (G2), part G1 of hand bc's plan in the cut of 2026-11-14 (G1 = the coevaluation
level + N's box move): the left side `nestedCoevLHSMirror` of `SortBotLevelsCoevGen` (the bottom route's extraction of `C'_S` first, at the
strand `R'`, then the front `F3 = N ⊙ R•_P ⊙ (U_P ⊗ C'_P)` of the composite box past the `S`-closing, then the extraction of `C'_P` inside the
slot `C'_R ⊗ (−)` at the strand `S'`) equals the canonical route's `coevPGenMirror ≪≫ coevSGenMirror ≪≫ boxNGenMirror` (the extraction of `C'_P` first at the
strand `R'`, then that of `C'_S` and the box move of `N` inside the slot `(−) ⊗ U_{P'⊗P}`) followed by bc's structural conversion
`nestedCoevConvMirror` (`SortBotLevelsConv`: the `P`-closing split, the slot→carried reading of the `S`-closing at `Bx = P ⊗ P'`, and the
renesting of the prefix, the coevaluations and the boxes). Over `[MonoidalBicategoryWeak B]` with free letters; the instance on the
route's cells is by the `rfl` bridges of `SortBotLevelsCoev`. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`iterated_traces.tex` l. 1111, "all regions commute by the naturality of the monoidal symmetry map and the unit maps").
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]
variable {R R' S S' P P' V : B} (cR : unitObj B ⟶ R' ⊗ R) (cS : unitObj B ⟶ S' ⊗ S) (cP : unitObj B ⟶ P' ⊗ P) (eS : S ⊗ S' ⟶ unitObj B)
  (eP : P ⊗ P' ⟶ unitObj B) (M : R ⟶ S) (N : S ⟶ P) (tail : R' ⊗ P ⟶ V)

/-- Mirror of `nestedCoevLHS_eq` (`SortBotLevelsCoevEq`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). **G1, the nested-coevaluation identity.** Both sides are parallel composites of constraint 2-cells (the pseudonaturality
cells of `L•`, `R`, `a`, `a`, the tensorators and unit constraints of `⊗`, Stay's `λ` for `L•` = `runitInvTensor`, the pentRev, `ρ`)
on the free 1-cells `cR, cS, cP, eS, eP, M, N, tail`, so by the coherence theorem for monoidal bicategories (Gurski) they agree; the proof
below is by hand, in four steps.
(1) `coevPGenMirror` is the generic extraction `coevExtractMirror cR cP F` at the composite `F = M ⊙ T_S ⊙ N` taken as one box (MS's composite laws
`k2MirrorGen_comp_hom`, `k3MirrorGen_comp_hom`, `k8MirrorGen_comp_hom` at the seven factors), and `coevExtractMirror cR cP F` equals the PREFIX extraction
`pextMirror (cR ⊙ (F ⊗ 1)) cP = runitInvTensor P R' ; L•-nat (cR ⊙ (F ⊗ 1)) ; k16Gen cP P R' ; blockInterchange cP (cR ⊙ (F ⊗ 1))` up to the
tensorator bookkeeping `tensorLeftComp⁻¹ ; blockUnitMerge cP cR`: the two coherence facts are that `runitInvTensor` is natural in its
unitored object (the modification axiom of Stay's `λ`, `lunitAssocInv_block_isModif`, with the counit of `L`) and that the
`a`-naturality at `(C ⊗ U) ⊙ (U ⊗ f)` in its two factorizations agree (`assocNat` at a composite of `B × B × B`, the unit constraints).
(2) `coevSGenMirror ≪≫ boxNGenMirror` (minus the merge of the `P`-closing, which `nestedCoevConvMirror` splits again) is the slot lift `U_{P⊗P'} ⊗ θ` of
`θ := coevExtractMirror cR cS M ; k9MirrorGen..k12MirrorGen at N ; blockUnitMerge (1 ⊗ N_{S'}) (1 ⊗ M)` (the `S`-closing merges cancelling) — `pextMirror` is natural in
its prefix (naturality of `L•`'s cell and of the interchange in their 1-cell), so `pextMirror (cR ⊙ (F ⊗ 1)) ; (U ⊗ θ) = θ ; pextMirror Φ'` with
`Φ' = R•_I ⊙ (cS ⊗ cR) ⊙ ((1 ⊗ N_{S'}) ⊗ (1 ⊗ M)) ⊙ a_{P⊗S',S,R'} ⊙ (cl_P ⊗ 1)`: the right side is `θ ; pextMirror Φ' ; blockInterchange⁻¹ ;
blockUnitMerge ; nestedCoevConvMirror`.
(3) The left side is `θ` as well (its `blockInterchange` at `F3` splits at the three factors, `blockInterchange_comp_right_inv`, and the piece at
`1 ⊗ N_{S'}` commutes back past the box moves of `R•_P`, `U_P ⊗ C'_P` on disjoint factors) followed by the box moves of `R•_P` and `U_P ⊗ C'_P`,
the interchange with `1 ⊗ M`, the slot entry, `coevExtractMirror cS cP N` in the slot (= `pextMirror (cS ⊙ (1 ⊗ N_{S'})) cP` at the strand `S'`), the
distribution and the final interchange and merge.
(4) What remains is the compatibility of the prefix extraction with the carried `S`-structure: `pextMirror` of the unit `R•_P` and of the block
`U_P ⊗ C'_P` through `cl_P ⊗ 1`, `a`, `U ⊗ (1 ⊗ M)` at the strand `R'` (by the naturality of `L•` and of the interchange) equals the `S`-structure
passing them (`k9MirrorGen`–`k12MirrorGen` at `R•_P`, `U_P ⊗ C'_P`, the interchange) followed by their extraction inside the slot at the strand `S'`,
up to bc's slot→carried conversion: factor by factor, the modification axioms of `ρ` (`rightTwoUnitor_isModif` at `(C'_P, U_P)`: the
right unitor against the interchange), of `π` (`pentRev_isModif_weak` at `(C'_P, U_P, U_{S'}, U_S)`: `a`/`a`-naturality against the
pentRev), of Stay's `λ` in its strand (`lunitAssocInv_isModif` along `E'_S`, `1 ⊗ M`) and in its object (unit_IYZW for `λ` against `a`,
`a`; and `λ_{P,I}` against `ρ_{I,P}` for the right unitor `L_P`), each closed by the coherence of `⊙`. -/
theorem nestedCoevLHSMirror_eq :
    nestedCoevLHSMirror cR cS cP eS eP M N tail =
      coevPGenMirror cR cS cP eS eP M N tail ≪≫ coevSGenMirror cR cS cP eS eP M N tail ≪≫ boxNGenMirror cR cS cP eS eP M N tail ≪≫
        nestedCoevConvMirror cR cS cP eS eP M N tail := by
  rw [nestedCoevRHSMirror_eq, nestedCoevLHSMirror_split, remainderGenMirror_eq_core, sLevelGenMirror_eq]
  ext
  simp only [bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, Category.id_comp]
  bicategory

end Cattrace.MonoidalBicategory
