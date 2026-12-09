import Cattrace.Bicategory.Monoidal.DualPairStrictification
import Cattrace.Paper.ShadowEitherSide

/-!
# Swallowtail (C) read from the coevaluation outwards: the two triangle insertions agree

DAG node `lem_coherent_dual_pair_zigzag_coev` (G1's split of `lem_shadow_triangle_rotation`). Let
`(A', C', E', △, △')` be a lower one-sided dualizability datum for `A` (`def_shadow_functor_either_side`,
`Cattrace.ShadowDatum .lower A`, equivalently `Cattrace.OneDualizableData A`) which is a coherent dual
pair (`pstragowski_defn_coherent_dual_pair`), i.e. whose `△'` is the coherent `△'_coh` of
`pstragowski_thm_strictification_for_dual_pairs`. In Pstrągowski's letters the datum is the dual pair
`p = (L, R, e, c, α, β) = (A', A, E', C', △', △)` (`Cattrace.MonoidalBicategory.DualPair A' A`,
`OneDualizableData.toDualPair`): `L = A'`, `R = A`, `c = C' = p.coev : I → R ⊗ L = A ⊗ A'`,
`e = E' = p.ev : L ⊗ R = A' ⊗ A → I`, `β = △ = p.cuspR` (the cusp on `R = A`) and `α = △' = p.cuspL` (the cusp
on `L = A'`). The node's data, in these letters:

* `Z_C = (C' ⊗ C') ⊙ a_{A,A',A⊗A'} ⊙ (U_A ⊗ a^•_{A',A,A'}) ⊙ (U_A ⊗ (E' ⊗ U_{A'})) ⊙ (U_A ⊗ L_{A'})`, precomposed
  with the unit cell `I → I ⊗ I`, is `DualPair.zigzagCoevWord p = r•_I ⊙ (c ⊗ c) ⊙ a_{R,L,R⊗L} ⊙ (U_R ⊗ a•_{L,R,L}) ⊙
  (U_R ⊗ (e ⊗ U_L)) ⊙ (U_R ⊗ l_L) : I → R ⊗ L`: the two coevaluations, the first one's `L` and the second
  one's `R` consumed by `e`. The figure's two unit cells `l•_I`, `r•_I` are identified by
  `Swallowtail.lunitInvIsoRunitInv`; the word is taken with `r•_I`.
* `ζ_C^A`, "the structural 2-cell identifying `C' ⊙ (T ⊗ U_{A'})` with `Z_C` (tensorator and associator
  pseudonaturality cells, the unit cell at `I`)", is `DualPair.zetaCoevR p`: the cells of the top path of
  Pstrągowski's Figure 4 in the order of `DualPair.swallowtailCoev` (`coevUnitL`, `Swallowtail.lunitAssocInv`,
  `coevAssocInvStep`, `middleTwoUnitor`, `assocNat (𝟙 R) e (𝟙 L)`, `Swallowtail.pentagonInvLeft`,
  `Swallowtail.lunitInvIsoRunitInv`) followed by the first half `coevInterchangeFst` of the interchanger
  `coevInterchange`, `(I ⊗ c) ⊙ (c ⊗ U_{RL}) ≅ c ⊗ c`.
* `ζ_C^{A'}`, identifying `C' ⊙ (U_A ⊗ T')` with `Z_C`, is `DualPair.zetaCoevL p`: the cells of the bottom path,
  `coevUnitR`, `Swallowtail.runitAssoc`, `coevAssocStep⁻¹`, followed by the inverse of the second half
  `coevInterchangeSnd` of the interchanger, `(c ⊗ I) ⊙ (U_{RL} ⊗ c) ≅ c ⊗ c`.
* `ins_A = C' ◁ ((△ ⊗ U_{A'}) with the unit constraint) ; ζ_C^A` is `DualPair.insertTriangleCoevR p =
  (ρ_ c)⁻¹ ≫ c ◁ cuspRTensorL ≫ ζ_C^A` (`cuspRTensorL` is `β ⊗ U_L` with the unit constraint and the
  tensorators splitting `T_R ⊗ U_L` into five factors), and `ins_{A'} = C' ◁ (U_A ⊗ △') ; ζ_C^{A'}` is
  `DualPair.insertTriangleCoevL p = (ρ_ c)⁻¹ ≫ c ◁ tensorRCuspL ≫ ζ_C^{A'}`.

CLAIM (`DualPair.insertTriangleCoevR_eq_insertTriangleCoevL`, `sorry`): if `p` is coherent then
`ins_A = ins_{A'}` as 2-cells `c ⇒ Z_C`. This is Swallowtail (C) read from `c` outwards: the Swallowtail
composite `swallowtailCoev p : c ⇒ c` is `ins_A` followed by the inverse of `ins_{A'}` (both halves meet at
`Z_C`), and (C) says it is `𝟙 c`.

Source: Pstrągowski, *On dualizable objects in monoidal bicategories, framed surfaces and the Cobordism
Hypothesis* (`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`),
Definition `defin_coherent_dual_pair` and the Swallowtail composite (C), Figure `fig:axiom_2_coherent_dual_pair`
(lines 766-830; PDF Figure 4), Gray-monoid form lines 852-870; the reading "from `c` outwards" is the
node's (`proof_source.by = "document"`, the figure).

## The mirror (upper side)

The node is stated for the lower side, "upper by the mirror dictionary". An upper datum `d : ShadowDatum .upper A`
with dual `A'` is a 1-dualizability datum for `A'` with dual `A` (`ShadowDatum.upperToOneDualizableData`), whose dual
pair is `(L, R, e, c, α, β) = (A, A', E', C', △, △')` (`c = C' : I → A' ⊗ A = R ⊗ L`): the same theorem applied to it,
`ShadowDatum.insertTriangleCoevR_eq_L_upper`, says that inserting the triangle of `A'` (`β = △'`, on the left
strand `A'` of `C'`) or of `A` (`α = △`, on the right strand `A`) right after `C'` agree, with the meeting word
Pstrągowski's `(C' ⊗ C') ⊙ a_{A',A,A'⊗A} ⊙ (U_{A'} ⊗ a•_{A,A',A}) ⊙ (U_{A'} ⊗ (E' ⊗ U_A)) ⊙ (U_{A'} ⊗ L_A)`. This is the upper
statement as Swallowtail (C) *in `B`* for the upper dual pair; the word of the node's mirror dictionary
(the lower word with all tensor orders reversed, Swallowtail (C) in the reversed monoidal bicategory) differs
from it by coherence cells of `B` (pentagonator, 2-unitors) and is not stated here: a user needing it adds that
rebracketing. The roles of the two halves are exchanged on the upper side (`insertTriangleCoevR` inserts the
cusp on `R = A'`, `insertTriangleCoevL` the cusp on `L = A`).

## Main declarations (namespace `Cattrace.MonoidalBicategory.DualPair`, `p : DualPair L R`)

* `zigzagCoevWord p`, `cuspRTensorLTarget p`, `tensorRCuspLTarget p`: the meeting word `Z_C` and the two
  five-factor words `T_R ⊗ U_L`, `U_R ⊗ T_L` (split by the tensorators).
* `coevInterchangeFst p`, `coevInterchangeSnd p`: the two halves of `coevInterchange p`
  (`coevInterchange_eq_fst_trans_snd`).
* `zetaCoevR p`, `zetaCoevL p`: `ζ_C^A`, `ζ_C^{A'}` (isomorphisms); `insertTriangleCoevR p`, `insertTriangleCoevL p`:
  `ins_A`, `ins_{A'}`.
* `insertTriangleCoevR_eq_insertTriangleCoevL p h` (`sorry`): the claim, for `h : p.IsCoherent`.
* `Cattrace.OneDualizableData.insertTriangleCoevR_eq_L_withTriangleDual`,
  `Cattrace.ShadowDatum.insertTriangleCoevR_eq_L_lower`, `insertTriangleCoevR_eq_L_upper`: the claim in the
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

/-- The five whiskered factors of `β ⊗ U_L`'s target, `T_R ⊗ U_L` split by the tensorators (the target of
`cuspRTensorL`): `(l•_R ⊗ L) ⊙ ((c ⊗ R) ⊗ L) ⊙ (a_{R,L,R} ⊗ L) ⊙ ((R ⊗ e) ⊗ L) ⊙ (r_R ⊗ L)`. -/
abbrev cuspRTensorLTarget : R ⊗ L ⟶ R ⊗ L :=
  (lunitInv R ⊗ₘ 𝟙 L) ≫ ((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ≫ (assoc R L R ⊗ₘ 𝟙 L) ≫
    ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit R ⊗ₘ 𝟙 L)

/-- The five whiskered factors of `U_R ⊗ α`'s target, `U_R ⊗ T_L` split by the tensorators (the target of
`tensorRCuspL`): `(R ⊗ r•_L) ⊙ (R ⊗ (L ⊗ c)) ⊙ (R ⊗ a•_{L,R,L}) ⊙ (R ⊗ (e ⊗ L)) ⊙ (R ⊗ l_L)`. -/
abbrev tensorRCuspLTarget : R ⊗ L ⟶ R ⊗ L :=
  (𝟙 R ⊗ₘ runitInv L) ≫ (𝟙 R ⊗ₘ (𝟙 L ⊗ₘ p.coev)) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫
    (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)

/-- The node's `Z_C`, the meeting word of the two paths of Swallowtail (C) (the figure's node
`(R ⊗ L) ⊗ (R ⊗ L)` reached through `c ⊗ c`): `r•_I ⊙ (c ⊗ c) ⊙ a_{R,L,R⊗L} ⊙ (R ⊗ a•_{L,R,L}) ⊙ (R ⊗ (e ⊗ L)) ⊙ (R ⊗ l_L)
: I → R ⊗ L`, two coevaluations, the first one's `L` and the second one's `R` consumed by `e`; the unit cell
in front is the figure's `r•_I` (its `l•_I` is identified with it by `Swallowtail.lunitInvIsoRunitInv`). -/
def zigzagCoevWord : unitObj B ⟶ R ⊗ L :=
  runitInv (unitObj B) ≫ (p.coev ⊗ₘ p.coev) ≫ assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫
    (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)

/-- The first half of the interchanger `coevInterchange`: `(I ⊗ c) ⊙ (c ⊗ U_{RL}) ≅ c ⊗ c`, the inverse
tensorator followed by `⊗` applied to `(l°_c, r°_c)`. -/
def coevInterchangeFst :
    (𝟙 (unitObj B) ⊗ₘ p.coev) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ L)) ≅ p.coev ⊗ₘ p.coev :=
  ((tensorFun B).mapComp (𝟙 (unitObj B) ×ₘ p.coev) (p.coev ×ₘ 𝟙 (R ⊗ L))).symm ≪≫
    (tensorFun B).map₂Iso (Iso.prod (λ_ p.coev) (ρ_ p.coev))

/-- The second half of the interchanger `coevInterchange`: `c ⊗ c ≅ (c ⊗ I) ⊙ (U_{RL} ⊗ c)`, `⊗` applied to
`(r°_c⁻¹, l°_c⁻¹)` followed by the tensorator. -/
def coevInterchangeSnd :
    p.coev ⊗ₘ p.coev ≅ (p.coev ⊗ₘ 𝟙 (unitObj B)) ≫ (𝟙 (R ⊗ L) ⊗ₘ p.coev) :=
  (tensorFun B).map₂Iso (Iso.prod (ρ_ p.coev).symm (λ_ p.coev).symm) ≪≫
    (tensorFun B).mapComp (p.coev ×ₘ 𝟙 (unitObj B)) (𝟙 (R ⊗ L) ×ₘ p.coev)

/-- The interchanger is the composite of its two halves. -/
theorem coevInterchange_eq_fst_trans_snd :
    p.coevInterchange = p.coevInterchangeFst ≪≫ p.coevInterchangeSnd :=
  Iso.ext (by simp [coevInterchange, coevInterchangeFst, coevInterchangeSnd])

/-- The node's `ζ_C^A`: the structural isomorphism from `c ⊙ (T_R ⊗ U_L)` (split by the tensorators) to the
meeting word `Z_C`, the cells of the top path of Figure 4 in the order of `swallowtailCoev`: `c ≅ l•_I ⊙ (I ⊗ c)
⊙ l_{RL}` (`coevUnitL`); `l_{RL} ⊙ (l•_R ⊗ L) ≅ a•_{I,R,L}` (`lunitAssocInv`, the 2-unitor `λ`); the naturality of
`a•` at `(c, U_R, U_L)` with the unit constraint (`coevAssocInvStep`); `r_R ⊗ L ≅ a_{R,I,L} ⊙ (R ⊗ l_L)`
(`middleTwoUnitor`, `μ`); the naturality of `a` at `(U_R, e, U_L)` (`assocNat`); the pentagonator
(`pentagonInvLeft`); `l•_I ≅ r•_I` (`lunitInvIsoRunitInv`); and the first half of the interchanger,
`(I ⊗ c) ⊙ (c ⊗ U_{RL}) ≅ c ⊗ c` (`coevInterchangeFst`). Between the cells `≪⊗≫` inserts the associators of `B`. -/
def zetaCoevR : p.coev ≫ p.cuspRTensorLTarget ≅ p.zigzagCoevWord :=
  whiskerRightIso p.coevUnitL _ ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ p.coev)
      (whiskerRightIso (lunitAssocInv R L)
        (((p.coev ⊗ₘ 𝟙 R) ⊗ₘ 𝟙 L) ≫ (assoc R L R ⊗ₘ 𝟙 L) ≫ ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫
          (runit R ⊗ₘ 𝟙 L)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ p.coev)
      (whiskerRightIso p.coevAssocInvStep
        ((assoc R L R ⊗ₘ 𝟙 L) ≫ ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L) ≫ (runit R ⊗ₘ 𝟙 L)))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ p.coev)
      (whiskerLeftIso (p.coev ⊗ₘ 𝟙 (R ⊗ L)) (whiskerLeftIso (assocInv (R ⊗ L) R L)
        (whiskerLeftIso (assoc R L R ⊗ₘ 𝟙 L) (whiskerLeftIso ((𝟙 R ⊗ₘ p.ev) ⊗ₘ 𝟙 L)
          (middleTwoUnitor R L)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ p.coev)
      (whiskerLeftIso (p.coev ⊗ₘ 𝟙 (R ⊗ L)) (whiskerLeftIso (assocInv (R ⊗ L) R L)
        (whiskerLeftIso (assoc R L R ⊗ₘ 𝟙 L)
          (whiskerRightIso (assocNat (𝟙 R) p.ev (𝟙 L)) (𝟙 R ⊗ₘ lunit L)))))) ≪⊗≫
    whiskerLeftIso (lunitInv (unitObj B)) (whiskerLeftIso (𝟙 (unitObj B) ⊗ₘ p.coev)
      (whiskerLeftIso (p.coev ⊗ₘ 𝟙 (R ⊗ L))
        (whiskerRightIso (pentagonInvLeft R L R L)
          ((𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L))))) ≪⊗≫
    whiskerRightIso lunitInvIsoRunitInv
      ((𝟙 (unitObj B) ⊗ₘ p.coev) ≫ (p.coev ⊗ₘ 𝟙 (R ⊗ L)) ≫ assoc R L (R ⊗ L) ≫
        (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B))
      (whiskerRightIso p.coevInterchangeFst
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫
          (𝟙 R ⊗ₘ lunit L)))

/-- The node's `ζ_C^{A'}`: the structural isomorphism from `c ⊙ (U_R ⊗ T_L)` (split by the tensorators) to the
meeting word `Z_C`, the cells of the bottom path of Figure 4, read from `c` outwards (the inverses of the
last cells of `swallowtailCoev`): `c ≅ r•_I ⊙ (c ⊗ I) ⊙ r_{RL}` (`coevUnitR`); `r_{RL} ⊙ (R ⊗ r•_L) ≅ a_{R,L,I}`
(`runitAssoc`, the 2-unitor `ρ`); the inverse of the naturality of `a` at `(U_R, U_L, c)` with the unit constraint
(`coevAssocStep⁻¹`); and the inverse of the second half of the interchanger, `(c ⊗ I) ⊙ (U_{RL} ⊗ c) ≅ c ⊗ c`
(`coevInterchangeSnd⁻¹`). -/
def zetaCoevL : p.coev ≫ p.tensorRCuspLTarget ≅ p.zigzagCoevWord :=
  whiskerRightIso p.coevUnitR _ ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (p.coev ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso (runitAssoc R L)
        ((𝟙 R ⊗ₘ (𝟙 L ⊗ₘ p.coev)) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫
          (𝟙 R ⊗ₘ lunit L)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B)) (whiskerLeftIso (p.coev ⊗ₘ 𝟙 (unitObj B))
      (whiskerRightIso p.coevAssocStep.symm
        ((𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫ (𝟙 R ⊗ₘ lunit L)))) ≪⊗≫
    whiskerLeftIso (runitInv (unitObj B))
      (whiskerRightIso p.coevInterchangeSnd.symm
        (assoc R L (R ⊗ L) ≫ (𝟙 R ⊗ₘ assocInv L R L) ≫ (𝟙 R ⊗ₘ (p.ev ⊗ₘ 𝟙 L)) ≫
          (𝟙 R ⊗ₘ lunit L)))

/-- The node's `ins_A`: the triangle of `R` (`β`, the paper's `△` on `A = R`) inserted on the strand `R` right
after `c`, `c ◁ (β ⊗ U_L)` with the unit constraint and the splitting tensorators (`cuspRTensorL`), followed by
`ζ_C^A`: a 2-cell `c ⇒ Z_C`. -/
abbrev insertTriangleCoevR : p.coev ⟶ p.zigzagCoevWord :=
  (ρ_ p.coev).inv ≫ p.coev ◁ p.cuspRTensorL.hom ≫ p.zetaCoevR.hom

/-- The node's `ins_{A'}`: the triangle of `L` (`α`, the paper's `△'` on `A' = L`) inserted on the strand `L` right
after `c`, `c ◁ (U_R ⊗ α)` with the unit constraint and the splitting tensorators (`tensorRCuspL`), followed by
`ζ_C^{A'}`: a 2-cell `c ⇒ Z_C`. -/
abbrev insertTriangleCoevL : p.coev ⟶ p.zigzagCoevWord :=
  (ρ_ p.coev).inv ≫ p.coev ◁ p.tensorRCuspL.hom ≫ p.zetaCoevL.hom

/-- DAG node `lem_coherent_dual_pair_zigzag_coev`: for a coherent dual pair, inserting the triangle of `R`
(`ins_A = insertTriangleCoevR`) or the triangle of `L` (`ins_{A'} = insertTriangleCoevL`) right after the
coevaluation gives the same 2-cell `c ⇒ Z_C`. For the lower one-sided datum `(A', C', E', △, △'_coh)` of the
paper this reads `C' ◁ (△ ⊗ U_{A'}) ; ζ_C^A = C' ◁ (U_A ⊗ △'_coh) ; ζ_C^{A'}` (the form `lem_shadow_triangle_rotation`,
step 7, and `lem_shadow_zigzag_transport_eq_rearrangement`, (t6), use).

**Proof** (the node's two steps).

* Step 1, Swallowtail (C) unpacked. `swallowtailCoev p` is the pasting of Figure 4 from its top boundary
  `c ⊙ U_{RL}` to its bottom boundary `c ⊙ U_{RL}`; its first factors `(ρ_ c)⁻¹ ≫ c ◁ cuspRTensorL ≫ coevUnitL ≫
  lunitAssocInv ≫ coevAssocInvStep ≫ middleTwoUnitor ≫ assocNat ≫ pentagonInvLeft ≫ lunitInvIsoRunitInv` are
  `insertTriangleCoevR` up to the first half of the interchanger, and its last factors `coevAssocStep ≫
  runitAssoc⁻¹ ≫ coevUnitR⁻¹ ≫ c ◁ tensorRCuspL⁻¹ ≫ (ρ_ c)` are the inverse of `insertTriangleCoevL` up to the
  second half; the two paths meet at the figure's node `(R ⊗ L) ⊗ (R ⊗ L)`, i.e. at `Z_C`, where the interchanger
  `coevInterchange = coevInterchangeFst ≪≫ coevInterchangeSnd` (`coevInterchange_eq_fst_trans_snd`) is split.
  Hence, unfolding the definitions and using only the associativity of `≫` and the fact that `⊗≫`, `≪⊗≫` insert
  the same coherence isomorphisms of `B` between the same bracketings (Mathlib's `bicategoricalComp`,
  `bicategoricalIsoComp`, the `bicategory` tactic): `swallowtailCoev p = insertTriangleCoevR p ≫
  (insertTriangleCoevL p)⁻¹`, where `(insertTriangleCoevL p)⁻¹ = (zetaCoevL p).inv ≫ c ◁ (tensorRCuspL p).inv ≫
  (ρ_ c).hom`, every factor of `insertTriangleCoevL` being invertible.
* Step 2, coherence. `h.swallowtail_coev : swallowtailCoev p = 𝟙 c` (the datum's `△'` is the coherent
  `△'_coh`, `pstragowski_thm_strictification_for_dual_pairs`, `OneDualizableData.existsUnique_triangleDual_isCoherent`).
  So `insertTriangleCoevR p ≫ (insertTriangleCoevL p)⁻¹ = 𝟙 c`, and composing on the right with
  `insertTriangleCoevL p` gives `insertTriangleCoevR p = insertTriangleCoevL p`. ∎ -/
theorem insertTriangleCoevR_eq_insertTriangleCoevL (h : p.IsCoherent) :
    p.insertTriangleCoevR = p.insertTriangleCoevL := by
  -- Step 1: Swallowtail (C) is `ins_A` followed by the inverse of `ins_{A'}`, both meeting at `Z_C`.
  have key : p.swallowtailCoev =
      p.insertTriangleCoevR ≫ p.zetaCoevL.inv ≫ p.coev ◁ p.tensorRCuspL.inv ≫ (ρ_ p.coev).hom := by
    dsimp only [swallowtailCoev, insertTriangleCoevR, zetaCoevR, zetaCoevL, bicategoricalIsoComp,
      Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
    rw [coevInterchange_eq_fst_trans_snd]
    dsimp only [Iso.trans]
    simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
    bicategory
  -- Step 2: coherence, `swallowtailCoev p = 𝟙 c`, and cancellation of the invertible `ins_{A'}`.
  have hX : (p.zetaCoevL.inv ≫ p.coev ◁ p.tensorRCuspL.inv ≫ (ρ_ p.coev).hom) ≫
      p.insertTriangleCoevL = 𝟙 _ := by
    simp [insertTriangleCoevL]
  have h1 : p.insertTriangleCoevR ≫
      (p.zetaCoevL.inv ≫ p.coev ◁ p.tensorRCuspL.inv ≫ (ρ_ p.coev).hom) = 𝟙 _ := by
    rw [← key]; exact h.swallowtail_coev
  calc p.insertTriangleCoevR
      = (p.insertTriangleCoevR ≫ (p.zetaCoevL.inv ≫ p.coev ◁ p.tensorRCuspL.inv ≫ (ρ_ p.coev).hom)) ≫
          p.insertTriangleCoevL := by rw [Category.assoc, hX, Category.comp_id]
    _ = p.insertTriangleCoevL := by rw [h1, Category.id_comp]

end DualPair

end Cattrace.MonoidalBicategory

namespace Cattrace.OneDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B} (d : OneDualizableData A)

/-- The claim in the paper's letters, for the lower datum `(A', C', E', △, △')` with `△'` replaced by a `t'`
making it coherent (the `△'_coh` of `existsUnique_triangleDual_isCoherent`): the dual pair is
`(d.withTriangleDual t').toDualPair = (A', A, E', C', t', △)`, `insertTriangleCoevR` inserts `△` on `A` and
`insertTriangleCoevL` inserts `t'` on `A'`. -/
theorem insertTriangleCoevR_eq_L_withTriangleDual (t' : 𝟙 d.dual ≅ triangleOneCellDual d.coev d.ev)
    (h : (d.withTriangleDual t').toDualPair.IsCoherent) :
    (d.withTriangleDual t').toDualPair.insertTriangleCoevR =
      (d.withTriangleDual t').toDualPair.insertTriangleCoevL :=
  DualPair.insertTriangleCoevR_eq_insertTriangleCoevL _ h

end Cattrace.OneDualizableData

namespace Cattrace.ShadowDatum

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B}

/-- The claim for a lower shadow datum `(A', C', E', △, △')` (`def_shadow_functor_either_side`) which is a
coherent dual pair: its dual pair is `(A', A, E', C', △', △)` (`toOneDualizableData`, `toDualPair`, every
field `rfl`), so `insertTriangleCoevR` inserts the triangle `△` of `A` and `insertTriangleCoevL` the triangle
`△'` of `A'`: the node's `ins_A = ins_{A'}` of the lower side. -/
theorem insertTriangleCoevR_eq_L_lower (d : ShadowDatum .lower A)
    (h : d.toOneDualizableData.toDualPair.IsCoherent) :
    d.toOneDualizableData.toDualPair.insertTriangleCoevR =
      d.toOneDualizableData.toDualPair.insertTriangleCoevL :=
  DualPair.insertTriangleCoevR_eq_insertTriangleCoevL _ h

/-- The mirror, for an upper shadow datum `(A', C', E', △, △')` with `C' : I → A' ⊗ A` (the module docstring,
"The mirror"): its dual pair is `(A, A', E', C', △, △')` (`upperToOneDualizableData`, `toDualPair`), so here
`insertTriangleCoevR` inserts the triangle `△'` of `A'` on the left strand of `C'` and `insertTriangleCoevL` the
triangle `△` of `A` on the right strand, meeting at Pstrągowski's word for this pair in `B`. -/
theorem insertTriangleCoevR_eq_L_upper (d : ShadowDatum .upper A)
    (h : d.upperToOneDualizableData.toDualPair.IsCoherent) :
    d.upperToOneDualizableData.toDualPair.insertTriangleCoevR =
      d.upperToOneDualizableData.toDualPair.insertTriangleCoevL :=
  DualPair.insertTriangleCoevR_eq_insertTriangleCoevL _ h

end Cattrace.ShadowDatum
