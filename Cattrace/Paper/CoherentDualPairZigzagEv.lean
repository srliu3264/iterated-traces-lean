import Cattrace.Bicategory.Monoidal.DualPairStrictification
import Cattrace.Paper.ShadowEitherSide

/-!
# Swallowtail (E) read from the evaluation backwards: the two triangle insertions agree

DAG node `lem_coherent_dual_pair_zigzag_ev` (G1's split of `lem_shadow_triangle_rotation`; the mirror of
`lem_coherent_dual_pair_zigzag_coev`, `Cattrace.Paper.CoherentDualPairZigzagCoev`, at the evaluation). Let
`(A', C', E', △, △')` be a lower one-sided dualizability datum for `A` (`def_shadow_functor_either_side`,
`Cattrace.ShadowDatum .lower A`, equivalently `Cattrace.OneDualizableData A`) which is a coherent dual
pair (`pstragowski_defn_coherent_dual_pair`), i.e. whose `△'` is the coherent `△'_coh` of
`pstragowski_thm_strictification_for_dual_pairs`. In Pstrągowski's letters the datum is the dual pair
`p = (L, R, e, c, α, β) = (A', A, E', C', △', △)` (`Cattrace.MonoidalBicategory.DualPair A' A`,
`OneDualizableData.toDualPair`): `L = A'`, `R = A`, `c = C' = p.coev : I → R ⊗ L = A ⊗ A'`,
`e = E' = p.ev : L ⊗ R = A' ⊗ A → I`, `β = △ = p.cuspR` (the cusp on `R = A`) and `α = △' = p.cuspL` (the cusp
on `L = A'`). The node's data, in these letters:

* `Z_E ⊙ L_I`, the word `A' ⊗ A → I ⊗ I → I` where the two paths of Figure 3 meet, is
  `DualPair.zigzagEvWord p = (L ⊗ l•_R) ⊙ (L ⊗ (c ⊗ R)) ⊙ (L ⊗ a_{R,L,R}) ⊙ a•_{L,R,L⊗R} ⊙ (e ⊗ e) ⊙ r_I : L ⊗ R → I`:
  one coevaluation between the two strands and the two evaluations, the figure's node `(LR)(LR)` reached
  through `e ⊗ e`. It is the 1-cell of `DualPair.swallowtailEv` at the interchanger `evInterchange`, with the
  interchanger split in the middle (`evInterchange_eq_fst_trans_snd`); the figure's two unit cells
  `l_I`, `r_I : I ⊗ I → I` are identified by `υ_I` (`unitorsAgreeIso`), and the word is taken with `r_I`, the
  unit cell of the bottom path. The node writes the word as `(R^•_{A'} ⊗ U_A) ⊙ ((U_{A'} ⊗ C') ⊗ U_A) ⊙ a ⊙
  (U_{A'} ⊗ a) ⊙ (E' ⊗ E') ⊙ L_I`, with the head of the top path: the two words differ by the cells
  `μ_{L,R}` (`Swallowtail.runitInvAssoc`), the naturality of `a` at `(U_L, c, U_R)` (`assocNat`) and `υ_I`,
  which `swallowtailEv` applies before the interchanger and which are therefore part of `ζ_E^{A'}` here;
  the claim `ins_A = ins_{A'}` is the same equation postcomposed with that invertible 2-cell.
* `ζ_E^A`, "the structural 2-cell identifying `(U_{A'} ⊗ T) ⊙ E'` with `Z_E ⊙ L_I`", is `DualPair.zetaEvR p`:
  the cells of the bottom path of Figure 3 read from `e` backwards (the inverses of the last cells of
  `DualPair.swallowtailEv`): `evUnitR`, `Swallowtail.tensorRunitRunitInv`, `evAssocInvStep⁻¹`, and the inverse
  of the second half `evInterchangeSnd` of the interchanger, `(U_{LR} ⊗ e) ⊙ (e ⊗ I) ≅ e ⊗ e`.
* `ζ_E^{A'}`, identifying `(T' ⊗ U_A) ⊙ E'` with `Z_E ⊙ L_I`, is `DualPair.zetaEvL p`: the cells of the top path
  in the order of `swallowtailEv` (`evUnitL`, `Swallowtail.lunitTensorLunitInv`, `evAssocStep`,
  `Swallowtail.pentagonInvRight⁻¹`, `assocNat (𝟙 L) c (𝟙 R)`, `Swallowtail.runitInvAssoc`), followed by the
  first half `evInterchangeFst` of the interchanger, `(e ⊗ U_{LR}) ⊙ (I ⊗ e) ≅ e ⊗ e`, and `υ_I : l_I ≅ r_I`.
* `ins_A = ((U_{A'} ⊗ △) with the unit constraint) ▷ E' ; ζ_E^A` is `DualPair.insertTriangleEvR p =
  (λ_ e)⁻¹ ≫ tensorLCuspR ▷ e ≫ ζ_E^A` (`tensorLCuspR` is `U_L ⊗ β` with the unit constraint and the
  tensorators splitting `U_L ⊗ T_R` into five factors), and `ins_{A'} = (△' ⊗ U_A) ▷ E' ; ζ_E^{A'}` is
  `DualPair.insertTriangleEvL p = (λ_ e)⁻¹ ≫ cuspLTensorR ▷ e ≫ ζ_E^{A'}`.

CLAIM (`DualPair.insertTriangleEvR_eq_insertTriangleEvL`, `sorry`): if `p` is coherent then
`ins_A = ins_{A'}` as 2-cells `e ⇒ Z_E ⊙ l_I`. This is Swallowtail (E) read from `e` backwards: the Swallowtail
composite `swallowtailEv p : e ⇒ e` is `ins_{A'}` followed by the inverse of `ins_A` (both halves meet at
`Z_E ⊙ l_I`), and (E) says it is `𝟙 e`.

Source: Pstrągowski, *On dualizable objects in monoidal bicategories, framed surfaces and the Cobordism
Hypothesis* (`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`),
Definition `defin_coherent_dual_pair` and the Swallowtail composite (E), Figure `fig:axiom_1_coherent_dual_pair`
(lines 700-765; PDF Figure 3), Gray-monoid form line 870 (`(U_L ⊗ β) ▷ e ; interchanger ; (α ⊗ U_R)⁻¹ ▷ e = id_e`);
the reading "from `e` backwards" is the node's (`proof_source.by = "document"`, the figure).

## The mirror (upper side)

The node is stated for the lower side, "upper by the mirror dictionary". An upper datum `d : ShadowDatum .upper A`
with dual `A'` is a 1-dualizability datum for `A'` with dual `A` (`ShadowDatum.upperToOneDualizableData`), whose dual
pair is `(L, R, e, c, α, β) = (A, A', E', C', △, △')` (`e = E' : A ⊗ A' = L ⊗ R → I`): the same theorem applied to it,
`ShadowDatum.insertTriangleEvR_eq_L_upper`, says that inserting the triangle of `A'` (`β = △'`, on the right
strand `A'` of `E'`) or of `A` (`α = △`, on the left strand `A`) right before `E'` agree, with the meeting word
Pstrągowski's `(A ⊗ L^•_{A'}) ⊙ (A ⊗ (C' ⊗ A')) ⊙ (A ⊗ a_{A',A,A'}) ⊙ a•_{A,A',A⊗A'} ⊙ (E' ⊗ E') ⊙ R_I`. This is the upper
statement as Swallowtail (E) *in `B`* for the upper dual pair; the word of the node's mirror dictionary
(the lower word with all tensor orders reversed, Swallowtail (E) in the reversed monoidal bicategory) differs
from it by coherence cells of `B` (pentagonator, 2-unitors) and is not stated here: a user needing it adds that
rebracketing. The roles of the two halves are exchanged on the upper side (`insertTriangleEvR` inserts the
cusp on `R = A'`, `insertTriangleEvL` the cusp on `L = A`).

## Main declarations (namespace `Cattrace.MonoidalBicategory.DualPair`, `p : DualPair L R`)

* `zigzagEvWord p`, `tensorLCuspRTarget p`, `cuspLTensorRTarget p`: the meeting word `Z_E ⊙ l_I` and the two
  five-factor words `U_L ⊗ T_R`, `T_L ⊗ U_R` (split by the tensorators).
* `evInterchangeFst p`, `evInterchangeSnd p`: the two halves of `evInterchange p`
  (`evInterchange_eq_fst_trans_snd`).
* `zetaEvR p`, `zetaEvL p`: `ζ_E^A`, `ζ_E^{A'}` (isomorphisms); `insertTriangleEvR p`, `insertTriangleEvL p`:
  `ins_A`, `ins_{A'}`.
* `insertTriangleEvR_eq_insertTriangleEvL p h` (`sorry`): the claim, for `h : p.IsCoherent`.
* `Cattrace.OneDualizableData.insertTriangleEvR_eq_L_withTriangleDual`,
  `Cattrace.ShadowDatum.insertTriangleEvR_eq_L_lower`, `insertTriangleEvR_eq_L_upper`: the claim in the
  paper's letters, for the datum with the coherent `△'_coh` of the strictification theorem and for a lower,
  resp. upper, shadow datum; all three apply the main theorem.

## Conventions

As in `Cattrace.Bicategory.Monoidal.CoherentDualPair`: composition is diagrammatic (`f ≫ g` is "`f` then `g`",
Pstrągowski's `g ∘ f`); `a•, l•, r•` are `assocInv`, `lunitInv`, `runitInv`; `X ⊗ f` is `𝟙 X ⊗ₘ f`; `I` is
`unitObj B`; the isomorphisms are glued with `≪⊗≫`, which inserts only the associators of `B` between two
bracketings of the same composite; every constraint cell of `⊗` is explicit. The ambient monoidal bicategory
is the fully weak one of `Cattrace.Bicategory.Monoidal.Basic` (`def_monoidal_bicategory`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

namespace DualPair

open Swallowtail

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {L R : B} (p : DualPair L R)

/-- The five whiskered factors of `U_L ⊗ β`'s target, `U_L ⊗ T_R` split by the tensorators (the target of
`tensorLCuspR`): `(L ⊗ l•_R) ⊙ (L ⊗ (c ⊗ R)) ⊙ (L ⊗ a_{R,L,R}) ⊙ (L ⊗ (R ⊗ e)) ⊙ (L ⊗ r_R)`. -/
abbrev tensorLCuspRTarget : L ⊗ R ⟶ L ⊗ R :=
  (𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫
    (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev)) ≫ (𝟙 L ⊗ₘ runit R)

/-- The five whiskered factors of `α ⊗ U_R`'s target, `T_L ⊗ U_R` split by the tensorators (the target of
`cuspLTensorR`): `(r•_L ⊗ R) ⊙ ((L ⊗ c) ⊗ R) ⊙ (a•_{L,R,L} ⊗ R) ⊙ ((e ⊗ L) ⊗ R) ⊙ (l_L ⊗ R)`. -/
abbrev cuspLTensorRTarget : L ⊗ R ⟶ L ⊗ R :=
  (runitInv L ⊗ₘ 𝟙 R) ≫ ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R) ≫ (assocInv L R L ⊗ₘ 𝟙 R) ≫
    ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R) ≫ (lunit L ⊗ₘ 𝟙 R)

/-- The node's `Z_E ⊙ L_I`, the meeting word of the two paths of Swallowtail (E) (the figure's node
`(L ⊗ R) ⊗ (L ⊗ R)` left through `e ⊗ e`):
`(L ⊗ l•_R) ⊙ (L ⊗ (c ⊗ R)) ⊙ (L ⊗ a_{R,L,R}) ⊙ a•_{L,R,L⊗R} ⊙ (e ⊗ e) ⊙ r_I : L ⊗ R → I`, one coevaluation inserted
between the two strands and the two evaluations consuming the four strands pairwise; the unit cell at the
end is the figure's `r_I` (its `l_I` is identified with it by `υ_I`, `unitorsAgreeIso`). It is the 1-cell of
`swallowtailEv` at the interchanger; the node's written word, with the head of the top path, differs from it
by `μ_{L,R}`, the naturality of `a` at `(U_L, c, U_R)` and `υ_I` (module docstring). -/
def zigzagEvWord : L ⊗ R ⟶ unitObj B :=
  (𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫ assocInv L R (L ⊗ R) ≫
    (p.ev ⊗ₘ p.ev) ≫ runit (unitObj B)

/-- The first half of the interchanger `evInterchange`: `(e ⊗ U_{LR}) ⊙ (I ⊗ e) ≅ e ⊗ e`, the inverse
tensorator followed by `⊗` applied to `(r°_e, l°_e)`. -/
def evInterchangeFst :
    (p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev) ≅ p.ev ⊗ₘ p.ev :=
  ((tensorFun B).mapComp (p.ev ×ₘ 𝟙 (L ⊗ R)) (𝟙 (unitObj B) ×ₘ p.ev)).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (ρ_ p.ev) (λ_ p.ev))

/-- The second half of the interchanger `evInterchange`: `e ⊗ e ≅ (U_{LR} ⊗ e) ⊙ (e ⊗ I)`, `⊗` applied to
`(l°_e⁻¹, r°_e⁻¹)` followed by the tensorator. -/
def evInterchangeSnd :
    p.ev ⊗ₘ p.ev ≅ (𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B)) :=
  (tensorFun B).map₂Iso (Iso.prod (λ_ p.ev).symm (ρ_ p.ev).symm) ≪≫
    (tensorFun B).mapComp (𝟙 (L ⊗ R) ×ₘ p.ev) (p.ev ×ₘ 𝟙 (unitObj B))

/-- The interchanger is the composite of its two halves. -/
theorem evInterchange_eq_fst_trans_snd :
    p.evInterchange = p.evInterchangeFst ≪≫ p.evInterchangeSnd :=
  Iso.ext (by simp [evInterchange, evInterchangeFst, evInterchangeSnd])

/-- The node's `ζ_E^A`: the structural isomorphism from `(U_L ⊗ T_R) ⊙ e` (split by the tensorators) to the
meeting word `Z_E ⊙ l_I`, the cells of the bottom path of Figure 3, read from `e` backwards (the inverses of
the last cells of `swallowtailEv`): `e ≅ r•_{LR} ⊙ (e ⊗ I) ⊙ r_I` (`evUnitR`); `(L ⊗ r_R) ⊙ r•_{LR} ≅ a•_{L,R,I}`
(`tensorRunitRunitInv`, the 2-unitor `ρ`); the inverse of the naturality of `a•` at `(U_L, U_R, e)` with the unit
constraint (`evAssocInvStep⁻¹`); and the inverse of the second half of the interchanger,
`(U_{LR} ⊗ e) ⊙ (e ⊗ I) ≅ e ⊗ e` (`evInterchangeSnd⁻¹`). -/
def zetaEvR : p.tensorLCuspRTarget ≫ p.ev ≅ p.zigzagEvWord :=
  whiskerLeftIso _ p.evUnitR ≪⊗≫
    whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev))
        (whiskerRightIso (tensorRunitRunitInv L R)
          ((p.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R)
        (whiskerRightIso p.evAssocInvStep.symm
          ((p.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
        (whiskerRightIso p.evInterchangeSnd.symm (runit (unitObj B))))))

/-- The node's `ζ_E^{A'}`: the structural isomorphism from `(T_L ⊗ U_R) ⊙ e` (split by the tensorators) to the
meeting word `Z_E ⊙ l_I`, the cells of the top path of Figure 3 in the order of `swallowtailEv`:
`e ≅ l•_{LR} ⊙ (I ⊗ e) ⊙ l_I` (`evUnitL`); `(l_L ⊗ R) ⊙ l•_{LR} ≅ a_{I,L,R}` (`lunitTensorLunitInv`, the 2-unitor `λ`);
the naturality of `a` at `(e, U_L, U_R)` with the unit constraint (`evAssocStep`); the pentagonator
(`pentagonInvRight⁻¹`); the naturality of `a` at `(U_L, c, U_R)` (`assocNat`); `(r•_L ⊗ R) ⊙ a_{L,I,R} ≅ L ⊗ l•_R`
(`runitInvAssoc`, the 2-unitor `μ`); the first half of the interchanger, `(e ⊗ U_{LR}) ⊙ (I ⊗ e) ≅ e ⊗ e`
(`evInterchangeFst`); and `υ_I : l_I ≅ r_I` (`unitorsAgreeIso`). Between the cells `≪⊗≫` inserts the associators
of `B`. -/
def zetaEvL : p.cuspLTensorRTarget ≫ p.ev ≅ p.zigzagEvWord :=
  whiskerLeftIso _ p.evUnitL ≪⊗≫
    whiskerLeftIso (runitInv L ⊗ₘ 𝟙 R) (whiskerLeftIso ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R)
      (whiskerLeftIso (assocInv L R L ⊗ₘ 𝟙 R) (whiskerLeftIso ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R)
        (whiskerRightIso (lunitTensorLunitInv L R)
          ((𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (runitInv L ⊗ₘ 𝟙 R) (whiskerLeftIso ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R)
      (whiskerLeftIso (assocInv L R L ⊗ₘ 𝟙 R)
        (whiskerRightIso p.evAssocStep ((𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (runitInv L ⊗ₘ 𝟙 R) (whiskerLeftIso ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R)
      (whiskerRightIso (pentagonInvRight L R L R).symm
        ((p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B)))) ≪⊗≫
    whiskerLeftIso (runitInv L ⊗ₘ 𝟙 R)
      (whiskerRightIso (assocNat (𝟙 L) p.coev (𝟙 R))
        ((𝟙 L ⊗ₘ assoc R L R) ≫ assocInv L R (L ⊗ R) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫
          (𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerRightIso (runitInvAssoc L R)
      ((𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫ assocInv L R (L ⊗ R) ≫
        (p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
        (whiskerRightIso p.evInterchangeFst (lunit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
        (whiskerLeftIso (p.ev ⊗ₘ p.ev) unitorsAgreeIso))))

/-- The node's `ins_A`: the triangle of `R` (`β`, the paper's `△` on `A = R`) inserted on the strand `R` right
before `e`, `(U_L ⊗ β) ▷ e` with the unit constraint and the splitting tensorators (`tensorLCuspR`), followed by
`ζ_E^A`: a 2-cell `e ⇒ Z_E ⊙ l_I`. -/
abbrev insertTriangleEvR : p.ev ⟶ p.zigzagEvWord :=
  (λ_ p.ev).inv ≫ p.tensorLCuspR.hom ▷ p.ev ≫ p.zetaEvR.hom

/-- The node's `ins_{A'}`: the triangle of `L` (`α`, the paper's `△'` on `A' = L`) inserted on the strand `L` right
before `e`, `(α ⊗ U_R) ▷ e` with the unit constraint and the splitting tensorators (`cuspLTensorR`), followed by
`ζ_E^{A'}`: a 2-cell `e ⇒ Z_E ⊙ l_I`. -/
abbrev insertTriangleEvL : p.ev ⟶ p.zigzagEvWord :=
  (λ_ p.ev).inv ≫ p.cuspLTensorR.hom ▷ p.ev ≫ p.zetaEvL.hom

/-- The first seven cells of `ζ_E^{A'}` (`zetaEvL`), through the first half of the interchanger: the word
ends with `(e ⊗ e) ⊙ l_I`, before `υ_I` turns `l_I` into `r_I`. A helper for the proof of the claim. -/
def zetaEvLPre :
    p.cuspLTensorRTarget ≫ p.ev ≅
      (𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫ assocInv L R (L ⊗ R) ≫
        (p.ev ⊗ₘ p.ev) ≫ lunit (unitObj B) :=
  whiskerLeftIso _ p.evUnitL ≪⊗≫
    whiskerLeftIso (runitInv L ⊗ₘ 𝟙 R) (whiskerLeftIso ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R)
      (whiskerLeftIso (assocInv L R L ⊗ₘ 𝟙 R) (whiskerLeftIso ((p.ev ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R)
        (whiskerRightIso (lunitTensorLunitInv L R)
          ((𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (runitInv L ⊗ₘ 𝟙 R) (whiskerLeftIso ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R)
      (whiskerLeftIso (assocInv L R L ⊗ₘ 𝟙 R)
        (whiskerRightIso p.evAssocStep ((𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B))))) ≪⊗≫
    whiskerLeftIso (runitInv L ⊗ₘ 𝟙 R) (whiskerLeftIso ((𝟙 L ⊗ₘ p.coev) ⊗ₘ 𝟙 R)
      (whiskerRightIso (pentagonInvRight L R L R).symm
        ((p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B)))) ≪⊗≫
    whiskerLeftIso (runitInv L ⊗ₘ 𝟙 R)
      (whiskerRightIso (assocNat (𝟙 L) p.coev (𝟙 R))
        ((𝟙 L ⊗ₘ assoc R L R) ≫ assocInv L R (L ⊗ R) ≫ (p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫
          (𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B))) ≪⊗≫
    whiskerRightIso (runitInvAssoc L R)
      ((𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫ assocInv L R (L ⊗ R) ≫
        (p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev) ≫ lunit (unitObj B)) ≪⊗≫
    whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
        (whiskerRightIso p.evInterchangeFst (lunit (unitObj B))))))

/-- `ζ_E^{A'}` is `zetaEvLPre` followed by `υ_I` on the unit cell (the bracketing of `≪⊗≫` apart). -/
theorem zetaEvL_eq :
    p.zetaEvL = p.zetaEvLPre ≪≫
      whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
        (whiskerLeftIso (p.ev ⊗ₘ p.ev) unitorsAgreeIso)))) :=
  Iso.ext (by
    dsimp only [zetaEvL, zetaEvLPre, bicategoricalIsoComp, Iso.trans, Iso.symm, whiskerLeftIso,
      whiskerRightIso]
    bicategory)

/-- The first three cells of `ζ_E^A` (`zetaEvR`), before the inverse of the second half of the
interchanger: the word ends with `((U_{LR} ⊗ e) ⊙ (e ⊗ U_I)) ⊙ r_I`. A helper for the proof of the claim. -/
def zetaEvRPre :
    p.tensorLCuspRTarget ≫ p.ev ≅
      (𝟙 L ⊗ₘ lunitInv R) ≫ (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R)) ≫ (𝟙 L ⊗ₘ assoc R L R) ≫ assocInv L R (L ⊗ R) ≫
        ((𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B))) ≫ runit (unitObj B) :=
  whiskerLeftIso _ p.evUnitR ≪⊗≫
    whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (𝟙 L ⊗ₘ (𝟙 R ⊗ₘ p.ev))
        (whiskerRightIso (tensorRunitRunitInv L R)
          ((p.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B)))))) ≪⊗≫
    whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R)
        (whiskerRightIso p.evAssocInvStep.symm
          ((p.ev ⊗ₘ 𝟙 (unitObj B)) ≫ runit (unitObj B))))) ≪⊗≫
    Iso.refl _

/-- `ζ_E^A` is `zetaEvRPre` followed by the inverse of the second half of the interchanger. -/
theorem zetaEvR_eq :
    p.zetaEvR = p.zetaEvRPre ≪≫
      whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
        (whiskerRightIso p.evInterchangeSnd.symm (runit (unitObj B)))))) :=
  Iso.ext (by
    dsimp only [zetaEvR, zetaEvRPre, bicategoricalIsoComp, Iso.trans, Iso.symm, whiskerLeftIso,
      whiskerRightIso]
    bicategory)

/-- The one interchange of the proof: `υ_I` acts on the unit cell `l_I` and the second half of the
interchanger on the factor `e ⊗ e` before it, so the two commute (`whisker_exchange`). -/
theorem unitorsAgree_evInterchangeSnd_exchange :
    (whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
        (whiskerLeftIso (p.ev ⊗ₘ p.ev) unitorsAgreeIso))))).hom ≫
      (whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
        (whiskerRightIso p.evInterchangeSnd.symm (runit (unitObj B))))))).inv =
    (whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
        (whiskerRightIso p.evInterchangeSnd (lunit (unitObj B))))))).hom ≫
      (whiskerLeftIso (𝟙 L ⊗ₘ lunitInv R) (whiskerLeftIso (𝟙 L ⊗ₘ (p.coev ⊗ₘ 𝟙 R))
      (whiskerLeftIso (𝟙 L ⊗ₘ assoc R L R) (whiskerLeftIso (assocInv L R (L ⊗ R))
        (whiskerLeftIso ((𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B))) unitorsAgreeIso))))).hom := by
  simp only [whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Iso.symm_inv, ← Bicategory.whiskerLeft_comp]
  rw [whisker_exchange]

/-- DAG node `lem_coherent_dual_pair_zigzag_ev`: for a coherent dual pair, inserting the triangle of `R`
(`ins_A = insertTriangleEvR`) or the triangle of `L` (`ins_{A'} = insertTriangleEvL`) right before the
evaluation gives the same 2-cell `e ⇒ Z_E ⊙ l_I`. For the lower one-sided datum `(A', C', E', △, △'_coh)` of the
paper this reads `(U_{A'} ⊗ △) ▷ E' ; ζ_E^A = (△'_coh ⊗ U_A) ▷ E' ; ζ_E^{A'}` (the form `lem_shadow_triangle_rotation`,
step 4, and `lem_shadow_zigzag_transport_eq_rearrangement`, (t3), use).

**Proof** (the node's two steps).

* Step 1, Swallowtail (E) unpacked. `swallowtailEv p` is the pasting of Figure 3 from its top boundary
  `U_{LR} ⊙ e` to its bottom boundary `U_{LR} ⊙ e`; its first factors `(λ_ e)⁻¹ ≫ cuspLTensorR ▷ e ≫ evUnitL ≫
  lunitTensorLunitInv ≫ evAssocStep ≫ pentagonInvRight⁻¹ ≫ assocNat ≫ runitInvAssoc` are `insertTriangleEvL`
  up to the first half of the interchanger and `υ_I`, and its last factors `evAssocInvStep ≫ tensorRunitRunitInv⁻¹
  ≫ evUnitR⁻¹ ≫ tensorLCuspR⁻¹ ▷ e ≫ (λ_ e)` are the inverse of `insertTriangleEvR` up to the second half; the
  two paths meet at the figure's node `(L ⊗ R) ⊗ (L ⊗ R)`, i.e. at `Z_E ⊙ l_I`, where the interchanger
  `evInterchange = evInterchangeFst ≪≫ evInterchangeSnd` (`evInterchange_eq_fst_trans_snd`) is split and `υ_I`
  (`unitorsAgreeIso`, the next region of the composite) is absorbed into `ζ_E^{A'}`. Hence, unfolding the
  definitions and using only the associativity of `≫` and the fact that `⊗≫`, `≪⊗≫` insert the same coherence
  isomorphisms of `B` between the same bracketings (Mathlib's `bicategoricalComp`, `bicategoricalIsoComp`, the
  `bicategory` tactic): `swallowtailEv p = insertTriangleEvL p ≫ (insertTriangleEvR p)⁻¹`, where
  `(insertTriangleEvR p)⁻¹ = (zetaEvR p).inv ≫ (tensorLCuspR p).inv ▷ e ≫ (λ_ e).hom`, every factor of
  `insertTriangleEvR` being invertible.
* Step 2, coherence. `h.swallowtail_ev : swallowtailEv p = 𝟙 e` (the datum's `△'` is the coherent `△'_coh`,
  `pstragowski_thm_strictification_for_dual_pairs`, `OneDualizableData.existsUnique_triangleDual_isCoherent`;
  either Swallowtail equation implies the other, `isCoherent_iff_swallowtail_ev`). So
  `insertTriangleEvL p ≫ (insertTriangleEvR p)⁻¹ = 𝟙 e`, and composing on the right with `insertTriangleEvR p`
  gives `insertTriangleEvL p = insertTriangleEvR p`. ∎ -/
theorem insertTriangleEvR_eq_insertTriangleEvL (h : p.IsCoherent) :
    p.insertTriangleEvR = p.insertTriangleEvL := by
  -- Step 1: Swallowtail (E) is `ins_{A'}` followed by the inverse of `ins_A`, both meeting at `Z_E ⊙ l_I`,
  -- up to the one interchange of `υ_I` with the second half of the interchanger; the rest is coherence.
  have key : p.swallowtailEv =
      p.insertTriangleEvL ≫ p.zetaEvR.inv ≫ p.tensorLCuspR.inv ▷ p.ev ≫ (λ_ p.ev).hom := by
    dsimp only [insertTriangleEvL, zigzagEvWord]
    rw [zetaEvL_eq, zetaEvR_eq, Iso.trans_hom, Iso.trans_inv]
    simp only [Category.assoc]
    rw [reassoc_of% p.unitorsAgree_evInterchangeSnd_exchange]
    dsimp only [swallowtailEv, zetaEvLPre, zetaEvRPre, bicategoricalIsoComp, Iso.trans, Iso.symm,
      whiskerLeftIso, whiskerRightIso]
    rw [evInterchange_eq_fst_trans_snd]
    dsimp only [Iso.trans]
    bicategory
  -- Step 2: coherence, `swallowtailEv p = 𝟙 e`, and cancellation of the invertible `ins_A`.
  have hX : (p.zetaEvR.inv ≫ p.tensorLCuspR.inv ▷ p.ev ≫ (λ_ p.ev).hom) ≫
      p.insertTriangleEvR = 𝟙 _ := by
    simp [insertTriangleEvR]
  have h1 : p.insertTriangleEvL ≫
      (p.zetaEvR.inv ≫ p.tensorLCuspR.inv ▷ p.ev ≫ (λ_ p.ev).hom) = 𝟙 _ := by
    rw [← key]; exact h.swallowtail_ev
  symm
  calc p.insertTriangleEvL
      = (p.insertTriangleEvL ≫ (p.zetaEvR.inv ≫ p.tensorLCuspR.inv ▷ p.ev ≫ (λ_ p.ev).hom)) ≫
          p.insertTriangleEvR := by rw [Category.assoc, hX, Category.comp_id]
    _ = p.insertTriangleEvR := by rw [h1, Category.id_comp]

end DualPair

end Cattrace.MonoidalBicategory

namespace Cattrace.OneDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B} (d : OneDualizableData A)

/-- The claim in the paper's letters, for the lower datum `(A', C', E', △, △')` with `△'` replaced by a `t'`
making it coherent (the `△'_coh` of `existsUnique_triangleDual_isCoherent`): the dual pair is
`(d.withTriangleDual t').toDualPair = (A', A, E', C', t', △)`, `insertTriangleEvR` inserts `△` on `A` and
`insertTriangleEvL` inserts `t'` on `A'`. -/
theorem insertTriangleEvR_eq_L_withTriangleDual (t' : 𝟙 d.dual ≅ triangleOneCellDual d.coev d.ev)
    (h : (d.withTriangleDual t').toDualPair.IsCoherent) :
    (d.withTriangleDual t').toDualPair.insertTriangleEvR =
      (d.withTriangleDual t').toDualPair.insertTriangleEvL :=
  DualPair.insertTriangleEvR_eq_insertTriangleEvL _ h

end Cattrace.OneDualizableData

namespace Cattrace.ShadowDatum

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B}

/-- The claim for a lower shadow datum `(A', C', E', △, △')` (`def_shadow_functor_either_side`) which is a
coherent dual pair: its dual pair is `(A', A, E', C', △', △)` (`toOneDualizableData`, `toDualPair`, every
field `rfl`), so `insertTriangleEvR` inserts the triangle `△` of `A` and `insertTriangleEvL` the triangle
`△'` of `A'`: the node's `ins_A = ins_{A'}` of the lower side. -/
theorem insertTriangleEvR_eq_L_lower (d : ShadowDatum .lower A)
    (h : d.toOneDualizableData.toDualPair.IsCoherent) :
    d.toOneDualizableData.toDualPair.insertTriangleEvR =
      d.toOneDualizableData.toDualPair.insertTriangleEvL :=
  DualPair.insertTriangleEvR_eq_insertTriangleEvL _ h

/-- The mirror, for an upper shadow datum `(A', C', E', △, △')` with `E' : A ⊗ A' → I` (the module docstring,
"The mirror"): its dual pair is `(A, A', E', C', △, △')` (`upperToOneDualizableData`, `toDualPair`), so here
`insertTriangleEvR` inserts the triangle `△'` of `A'` on the right strand of `E'` and `insertTriangleEvL` the
triangle `△` of `A` on the left strand, meeting at Pstrągowski's word for this pair in `B`. -/
theorem insertTriangleEvR_eq_L_upper (d : ShadowDatum .upper A)
    (h : d.upperToOneDualizableData.toDualPair.IsCoherent) :
    d.upperToOneDualizableData.toDualPair.insertTriangleEvR =
      d.upperToOneDualizableData.toDualPair.insertTriangleEvL :=
  DualPair.insertTriangleEvR_eq_insertTriangleEvL _ h

end Cattrace.ShadowDatum

