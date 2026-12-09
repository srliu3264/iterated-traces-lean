import Cattrace.Bicategory.Monoidal.CoherentDualPair
import Cattrace.Bicategory.Monoidal.StrictificationGray
import Cattrace.Bicategory.Monoidal.Quasistrict

/-!
# Strictification for dual pairs (Pstrągowski): the statements

DAG node `pstragowski_thm_strictification_for_dual_pairs`. Source: P. Pstrągowski, *On dualizable
objects in monoidal bicategories, framed surfaces and the Cobordism Hypothesis* (arXiv:1411.6691;
`literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`),
Theorem `thm:strictification_for_dual_pairs`, lines 835-840:

> If a dual pair `⟨L, R⟩_d` satisfies either of the Swallowtail equations, then it satisfies both of
> them. Moreover, if we keep the objects and (co)evaluation maps fixed, then for any choice of a cusp
> isomorphism `α` there is a unique cusp isomorphism `β` such that together they satisfy both
> Swallowtail equations. In particular any dual pair can be made coherent by only a change of `β`.

and its Corollary, lines 842-844: "Any dualizable object can be made part of a coherent dual pair."
The mirror of the second part (for every `β` a unique `α`) is the same theorem for the dual pair
`(R, L, e, c, β, α)` in the reversed monoidal bicategory; Pstrągowski's proof gives both directions
(node `pstragowski_thm_strictification_gray_case`, steps 9-10), and the mirror direction is the one
Proposition 6.11's repair needs (`lem_shadow_triangle_rotation`).

The dual pair `(L, R, e, c, α, β)` is `Cattrace.MonoidalBicategory.DualPair L R`
(`pstragowski_defn_dual_pair`: `ev`, `coev`, `cuspL = α`, `cuspR = β`), the Swallowtail composites
and coherence are `DualPair.swallowtailCoev`, `DualPair.swallowtailEv`, `DualPair.IsCoherent`,
`CoherentDualPair` (`pstragowski_defn_coherent_dual_pair`), in the fully weak monoidal bicategory of
`Cattrace.Bicategory.Monoidal.Basic` (`def_monoidal_bicategory`).

## Proof (the node's steps; every theorem below is stated with `sorry`)

1. **Gray-monoid case** (node `pstragowski_thm_strictification_gray_case`, Pstrągowski lines
   851-1245): in a Gray monoid, through the faithful hom-equivalences of his Lemma
   `lem:hom_equivalences`, both Swallowtail equations are equivalent to one equation `X = Y₀`, so each
   implies the other; and `(E)` solved for `β` (resp. `(C)` solved for `α`) by full faithfulness gives
   the unique coherent `β` for a given `α` (resp. `α` for a given `β`).
2. **Reduction to Gray monoids** (node `pstragowski_strictification_reduction_to_gray`, lines
   1591-1660, through `gurski_thm_coherence_gray_monoid`): transfers (1) and (2) from a Gray monoid
   equivalent to `B` to `B`. **Blocked**: the node is held on `coord/HUMAN.md`, question 1 (how weak
   the monoidal bicategory is); under options (B)/(C) the ambient bicategory is a Gray monoid and this
   step is vacuous, under option (A) it carries Gordon–Power–Street/Gurski coherence and
   Pstrągowski's appendix.
3. **Translation** to the paper's letters: a lower one-sided dualizability datum
   `(A', C', E', △, △')` is `Cattrace.OneDualizableData A` with `dual = A'`, `coev = C'`, `ev = E'`,
   `triangle = △`, `triangleDual = △'`, and `OneDualizableData.toDualPair` turns it into the dual pair
   `(L, R, e, c, α, β) = (A', A, E', C', △', △)`; part (2) in the direction "`β = △` given" yields the
   unique coherent `△'_coh` (`OneDualizableData.existsUnique_triangleDual_isCoherent`).

## Main declarations (namespace `Cattrace.MonoidalBicategory.DualPair`, `p : DualPair L R`)

* `p.withCuspR β'`, `p.withCuspL α'`: the dual pair with one cusp replaced (data, no `sorry`).
* `swallowtail_coev_of_ev`, `swallowtail_ev_of_coev`: part (1), each equation implies the other;
  `isCoherent_of_swallowtail_ev`, `isCoherent_of_swallowtail_coev`, `isCoherent_iff_swallowtail_ev`,
  `isCoherent_iff_swallowtail_coev`: the same as coherence.
* `existsUnique_cuspR_isCoherent`, `existsUnique_cuspL_isCoherent`: part (2) and its mirror.
* `exists_withCuspR_isCoherent`, `exists_withCuspL_isCoherent`: any dual pair becomes coherent by
  changing one cusp; `exists_coherentDualPair_of_leftDualizable`, `exists_coherentDualPair_of_dualPair`:
  the Corollary.
* `Cattrace.OneDualizableData.withTriangleDual`, `existsUnique_triangleDual_isCoherent`,
  `exists_triangleDual_isCoherent`: step 3, in the paper's letters.

The module of `def_shadow_functor_either_side` (`Cattrace.Paper.ShadowEitherSide`) is not imported:
its lower datum is `OneDualizableData` by `OneDualizableData.toShadowDatum`, every field `rfl`, so the
statements here are stated on `OneDualizableData` directly.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

namespace DualPair

variable {L R : B} (p : DualPair L R)

/-- The dual pair `p = (L, R, e, c, α, β)` with its cusp `β` replaced by `β'` and everything else
kept ("keep the objects and (co)evaluation maps fixed", Pstrągowski lines 837-838); the type of `β'`
is that of `cuspR`, written through the abbreviation `triangleOneCell` (`DualPair.cuspR_target`). -/
@[simps]
def withCuspR (β' : 𝟙 R ≅ triangleOneCell p.coev p.ev) : DualPair L R :=
  { p with cuspR := β' }

/-- The dual pair `p = (L, R, e, c, α, β)` with its cusp `α` replaced by `α'` and everything else
kept; the type of `α'` is that of `cuspL`, written through `triangleOneCellDual`
(`DualPair.cuspL_target`). -/
@[simps]
def withCuspL (α' : 𝟙 L ≅ triangleOneCellDual p.coev p.ev) : DualPair L R :=
  { p with cuspL := α' }

@[simp]
theorem withCuspR_withCuspR (β' β'' : 𝟙 R ≅ triangleOneCell p.coev p.ev) :
    (p.withCuspR β').withCuspR β'' = p.withCuspR β'' :=
  rfl

@[simp]
theorem withCuspL_withCuspL (α' α'' : 𝟙 L ≅ triangleOneCellDual p.coev p.ev) :
    (p.withCuspL α').withCuspL α'' = p.withCuspL α'' :=
  rfl

/-- Replacing `β` by itself changes nothing (the `simps` lemma `withCuspR_cuspR` is the projection
`(p.withCuspR β').cuspR = β'`). -/
@[simp]
theorem withCuspR_self : p.withCuspR p.cuspR = p :=
  rfl

/-- Replacing `α` by itself changes nothing (the `simps` lemma `withCuspL_cuspL` is the projection
`(p.withCuspL α').cuspL = α'`). -/
@[simp]
theorem withCuspL_self : p.withCuspL p.cuspL = p :=
  rfl

/-- **Strictification for dual pairs, part (1), (E) ⇒ (C)** (Pstrągowski, Theorem
`thm:strictification_for_dual_pairs`, lines 835-836: "If a dual pair satisfies either of the Swallowtail
equations, then it satisfies both of them"; DAG node `pstragowski_thm_strictification_for_dual_pairs`).
If the Swallowtail composite `(E)` around the evaluation is the identity, so is the composite `(C)`
around the coevaluation.

Proof (the node's steps 1-2). Step 1, the Gray-monoid case (`pstragowski_thm_strictification_gray_case`,
lines 851-1245): by Lemma `lem:hom_equivalences` the functors `Φ = (− ⊗ R) ⊙ (R ⊗ e)` and
`Ψ = (c ⊗ R) ⊙ (R ⊗ −)` on the hom-categories are faithful, and through them `(C)` and `(E)` are each
equivalent to the single equation `X = Y₀` between 2-cells `S ⊙ E₁ ⇒ S ⊙ (RL ⊗ c ⊗ R) ⊙ (R ⊗ e ⊗ LR) ⊙ E₁`,
by the naturality of the interchanger in both arguments, the unit fact `r_g⁻¹ ; (g ◁ β) = l_g⁻¹ ; (β ▷ g)`
for the invertible `β : U_R ⇒ g`, and the agreement of the two coherence cells `K_L = K_R` (the
compatibility of the interchanger with composition and one interchange square); hence `(E) ⇒ (C)`.
Step 2, the general case (`pstragowski_strictification_reduction_to_gray`, lines 1591-1660): the
statement is transferred from a Gray monoid equivalent to `B` (`gurski_thm_coherence_gray_monoid`) along
Pstrągowski's bicategories of dual pairs. That node is blocked on `coord/HUMAN.md`, question 1: under
options (B)/(C) it is vacuous, under (A) it needs the coherence theorem for monoidal bicategories. -/
theorem swallowtail_coev_of_ev (h : p.swallowtailEv = 𝟙 p.ev) : p.swallowtailCoev = 𝟙 p.coev := by
  have := MonoidalBicategory.isGrayMonoid (B := B)
  exact p.swallowtailCoev_iff_swallowtailEv_gray.mpr h

/-- **Strictification for dual pairs, part (1), (C) ⇒ (E)** (Pstrągowski, Theorem
`thm:strictification_for_dual_pairs`, lines 835-836; the direction he calls "analogous", line 870;
DAG node `pstragowski_thm_strictification_for_dual_pairs`). If the Swallowtail composite `(C)` is the
identity, so is `(E)`.

Proof: as `swallowtail_coev_of_ev`, with the roles of `(C)` and `(E)` exchanged: in the Gray-monoid
case (`pstragowski_thm_strictification_gray_case`, steps 2-8) both equations are equivalent to the same
equation `X = Y₀`, so the equivalence `(C) ⟺ (E)` contains this direction without any analogy; the
general case is the reduction `pstragowski_strictification_reduction_to_gray` (blocked on
`coord/HUMAN.md`, question 1; vacuous under its options (B)/(C)). -/
theorem swallowtail_ev_of_coev (h : p.swallowtailCoev = 𝟙 p.coev) : p.swallowtailEv = 𝟙 p.ev := by
  have := MonoidalBicategory.isGrayMonoid (B := B)
  exact p.swallowtailCoev_iff_swallowtailEv_gray.mp h

/-- Part (1) as a statement about coherence: a dual pair satisfying the Swallowtail equation `(E)` is
coherent (`swallowtail_coev_of_ev` supplies `(C)`). -/
theorem isCoherent_of_swallowtail_ev (h : p.swallowtailEv = 𝟙 p.ev) : p.IsCoherent :=
  ⟨p.swallowtail_coev_of_ev h, h⟩

/-- Part (1) as a statement about coherence: a dual pair satisfying the Swallowtail equation `(C)` is
coherent (`swallowtail_ev_of_coev` supplies `(E)`). -/
theorem isCoherent_of_swallowtail_coev (h : p.swallowtailCoev = 𝟙 p.coev) : p.IsCoherent :=
  ⟨h, p.swallowtail_ev_of_coev h⟩

/-- A dual pair is coherent iff it satisfies the Swallowtail equation `(E)` (part (1)). -/
theorem isCoherent_iff_swallowtail_ev : p.IsCoherent ↔ p.swallowtailEv = 𝟙 p.ev :=
  ⟨fun h => h.swallowtail_ev, p.isCoherent_of_swallowtail_ev⟩

/-- A dual pair is coherent iff it satisfies the Swallowtail equation `(C)` (part (1)). -/
theorem isCoherent_iff_swallowtail_coev : p.IsCoherent ↔ p.swallowtailCoev = 𝟙 p.coev :=
  ⟨fun h => h.swallowtail_coev, p.isCoherent_of_swallowtail_coev⟩

/-- **Strictification for dual pairs, part (2)** (Pstrągowski, Theorem
`thm:strictification_for_dual_pairs`, lines 837-839: "if we keep the objects and (co)evaluation maps
fixed, then for any choice of a cusp isomorphism `α` there is a unique cusp isomorphism `β` such that
together they satisfy both Swallowtail equations"; DAG node
`pstragowski_thm_strictification_for_dual_pairs`). With `L, R, e, c` and `α = p.cuspL` those of `p`,
there is exactly one cusp isomorphism `β'` such that `(L, R, e, c, α, β')` is coherent.

Proof (the node's steps 1-2). Step 1, the Gray-monoid case (`pstragowski_thm_strictification_gray_case`,
step 9): the Swallowtail equation `(E)` reads `Θ(β') = ω_α` for the functor
`Θ = (L ⊗ −) ⊙ e : G(R, R) → G(LR, I)` of Lemma `lem:hom_equivalences` and an invertible 2-cell `ω_α`
determined by `α` alone; `Θ` is fully faithful, so exactly one 2-cell `β'` satisfies it, and it is
invertible because `ω_α` is; by part (1) the pair is then coherent, and any coherent `β'` satisfies
`(E)`, hence is this one. Step 2, the general case: `pstragowski_strictification_reduction_to_gray`
(blocked on `coord/HUMAN.md`, question 1; vacuous under its options (B)/(C)). -/
theorem existsUnique_cuspR_isCoherent :
    ∃! β' : 𝟙 R ≅ triangleOneCell p.coev p.ev, (p.withCuspR β').IsCoherent := by
  have := MonoidalBicategory.isGrayMonoid (B := B)
  exact p.existsUnique_cuspR_isCoherent_gray

/-- **Strictification for dual pairs, part (2), mirror**: with `L, R, e, c` and `β = p.cuspR` those of
`p`, there is exactly one cusp isomorphism `α'` such that `(L, R, e, c, α', β)` is coherent
(Pstrągowski's statement for the dual pair `(R, L, e, c, β, α)` in the reversed monoidal bicategory,
node `pstragowski_thm_strictification_for_dual_pairs`; this is the direction `lem_shadow_triangle_rotation`
uses, with `β = △` the paper's triangle 2-cell).

Proof (the node's steps 1-2). Step 1, the Gray-monoid case (`pstragowski_thm_strictification_gray_case`,
step 10, written out without a reversed Gray monoid): the Swallowtail equation `(C)` reads
`Φ'(α') = ω'_β` for the functor `Φ' = c ⊙ (R ⊗ −) : G(L, L) → G(I, RL)` of Lemma `lem:hom_equivalences`
and an invertible `ω'_β` determined by `β` alone; `Φ'` is fully faithful, so exactly one invertible
`α'` satisfies it; by part (1) the pair is coherent, and any coherent `α'` satisfies `(C)`. Step 2,
the general case: `pstragowski_strictification_reduction_to_gray` (blocked on `coord/HUMAN.md`,
question 1). -/
theorem existsUnique_cuspL_isCoherent :
    ∃! α' : 𝟙 L ≅ triangleOneCellDual p.coev p.ev, (p.withCuspL α').IsCoherent := by
  have := MonoidalBicategory.isGrayMonoid (B := B)
  exact p.existsUnique_cuspL_isCoherent_gray

/-- **Corollary** (Pstrągowski, lines 839-840: "In particular any dual pair can be made coherent by
only a change of `β`"): the existence part of `existsUnique_cuspR_isCoherent`. -/
theorem exists_withCuspR_isCoherent :
    ∃ β' : 𝟙 R ≅ triangleOneCell p.coev p.ev, (p.withCuspR β').IsCoherent :=
  p.existsUnique_cuspR_isCoherent.exists

/-- **Corollary, mirror**: any dual pair can be made coherent by a change of `α` only; the existence
part of `existsUnique_cuspL_isCoherent`. -/
theorem exists_withCuspL_isCoherent :
    ∃ α' : 𝟙 L ≅ triangleOneCellDual p.coev p.ev, (p.withCuspL α').IsCoherent :=
  p.existsUnique_cuspL_isCoherent.exists

/-- Two coherent completions of the same `L, R, e, c, α` agree: the uniqueness part of
`existsUnique_cuspR_isCoherent`. -/
theorem cuspR_eq_of_isCoherent {β' β'' : 𝟙 R ≅ triangleOneCell p.coev p.ev}
    (h' : (p.withCuspR β').IsCoherent) (h'' : (p.withCuspR β'').IsCoherent) : β' = β'' :=
  p.existsUnique_cuspR_isCoherent.unique h' h''

/-- Two coherent completions of the same `L, R, e, c, β` agree: the uniqueness part of
`existsUnique_cuspL_isCoherent`. -/
theorem cuspL_eq_of_isCoherent {α' α'' : 𝟙 L ≅ triangleOneCellDual p.coev p.ev}
    (h' : (p.withCuspL α').IsCoherent) (h'' : (p.withCuspL α'').IsCoherent) : α' = α'' :=
  p.existsUnique_cuspL_isCoherent.unique h' h''

end DualPair

/-- **Corollary** (Pstrągowski, lines 842-844): a dual pair `⟨L, R⟩_d` can be completed to a coherent
dual pair `⟨L, R⟩_d` with the same `L, R, e, c, α` (`exists_withCuspR_isCoherent`). -/
theorem exists_coherentDualPair_of_dualPair {L R : B} (p : DualPair L R) :
    Nonempty (CoherentDualPair L R) :=
  let ⟨β', hβ⟩ := p.exists_withCuspR_isCoherent
  ⟨⟨p.withCuspR β', hβ⟩⟩

/-- **Corollary** (Pstrągowski, lines 842-844: "Any dualizable object can be made part of a coherent
dual pair"): if `L` is (left) dualizable (`LeftDualizable L`: `L` is part of some dual pair `⟨L, R⟩_d`),
then `L` is part of a coherent dual pair `⟨L, R⟩_d`. -/
theorem exists_coherentDualPair_of_leftDualizable {L : B} (h : LeftDualizable L) :
    ∃ R : B, Nonempty (CoherentDualPair L R) :=
  let ⟨R, ⟨p⟩⟩ := h
  ⟨R, exists_coherentDualPair_of_dualPair p⟩

end Cattrace.MonoidalBicategory

namespace Cattrace.OneDualizableData

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] {A : B} (d : OneDualizableData A)

/-- The lower one-sided dualizability datum `(A', C', E', △, △')` (Campbell–Ponto, Definition 6.4;
`Cattrace.OneDualizableData`, the lower datum of `def_shadow_functor_either_side`) with its second
triangle 2-cell `△'` replaced by `t'` and everything else kept. -/
@[simps]
def withTriangleDual (t' : 𝟙 d.dual ≅ triangleOneCellDual d.coev d.ev) : OneDualizableData A :=
  { d with triangleDual := t' }

/-- Replacing `△'` commutes with the dictionary to Pstrągowski's dual pairs: the dual pair of the
changed datum is the dual pair of the datum with `α = △'` changed (by `rfl`). -/
@[simp]
theorem toDualPair_withTriangleDual (t' : 𝟙 d.dual ≅ triangleOneCellDual d.coev d.ev) :
    (d.withTriangleDual t').toDualPair = d.toDualPair.withCuspL t' :=
  rfl

/-- **Strictification in the paper's letters** (the node's step 3): for the lower one-sided datum
`(A', C', E', △, △')` and its given `△`, there is a unique `△'_coh : U_{A'} ⇒ T'` such that
`(A', C', E', △, △'_coh)` is a coherent dual pair `(A', A, E', C', △'_coh, △)`; the datum's own `△'` is
replaced by it. This is `DualPair.existsUnique_cuspL_isCoherent` for the dual pair
`d.toDualPair = (A', A, E', C', △', △)` (`OneDualizableData.toDualPair`: `L = A' = d.dual`, `R = A`,
`e = E' = d.ev`, `c = C' = d.coev`, `α = △' = d.triangleDual`, `β = △ = d.triangle`), the direction
`lem_shadow_triangle_rotation` uses. -/
theorem existsUnique_triangleDual_isCoherent :
    ∃! t' : 𝟙 d.dual ≅ triangleOneCellDual d.coev d.ev,
      (d.withTriangleDual t').toDualPair.IsCoherent :=
  d.toDualPair.existsUnique_cuspL_isCoherent

/-- The existence part of `existsUnique_triangleDual_isCoherent`: every lower one-sided datum becomes
a coherent dual pair by changing `△'` only. -/
theorem exists_triangleDual_isCoherent :
    ∃ t' : 𝟙 d.dual ≅ triangleOneCellDual d.coev d.ev, (d.withTriangleDual t').toDualPair.IsCoherent :=
  d.existsUnique_triangleDual_isCoherent.exists

end Cattrace.OneDualizableData
