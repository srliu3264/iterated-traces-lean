import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1H_4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitStrandErase
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1FiredErase_P1
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1FiredErase_P2
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1FiredErase_P3
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1FiredErase_P4

/-! # `XiCoreL_S1FiredErase`: the fired chain of the s1-extraction is unit bookkeeping (statement)

STATEMENT MODULE (G2 worker a652, 2026-10-27 05:45Z; module `Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1FiredErase`; one `sorry`,
`xcLS1_firedErase`; helpers `xcLS1_fe`). Piece (F) of the Tail of the s1 identity (`XiCoreL_S1Id_Tail`, stage B of `xcLS1_id`, the left Ξ
programme of `lem_gamma1_slot_xi`): (T) `XiCoreL_S1Transport` (moves 40–45 = the transport of the sink along `xcLS1_HWZ`), (L)
`XiCoreL_S1Ladder` (landed: the fired chain and the frame-Z chain are the two sides of the transport), (U) `XiCoreL_S1UnitSide` (moves 46–52
= the transport along `xcLS1_HWPi`), (F) THIS: **the fired chain is unit bookkeeping**. Its own DAG node (blocked on
`lem_braiding_naturality_lunit_first`, like the HexVar leaves): `dag/nodes/lem_gamma1_slot_xi_left_s1_fired_erase.json` (draft with the freeze).

## What it says
`xcLS1_cellH d (unitObj B) : ((xcLS1_HWZ d).fill I).eval ≅ ((xcLS1_HWPi d).fill I).eval` is the chain of the s1-extraction at the UNIT
filling: the fourteen factors of `XiCoreL_S1H_1 … 4` with the pair `u` replaced by the unit object `I`, i.e. the degenerate letters
`⟦(1 9)▷(𝟙 7)⟧`, `⟦(𝟙 7 4)▷3⟧`, … braiding the unit strand, the degenerate hexagon splits `hexSVar₁W X Y I`, `hexRVar₁W I Y Z`, the
syllepses `nuW I X` and the interchanges. Erasing the unit strand (`UnitStrandErase`: `Obj.eraseHom = ε`, `Word.erase`, `Word.eraseNat`),
both stations become G4's fired letters `s2 … s7` of word 45 (`xcLS1_feHWZe`; `xcLS1_feHWPie` with `s1 = ⟦(1 2)▷I⟧` erased to identities),
which differ only in bracketing (`rebr`, braidings equal by `xcLS1_feBrE`). The statement: the modification square
`ε_s ◁ (rebr HWZe HWPie).hom ≫ (eraseNat HWPi).hom = (eraseNat HWZ).hom ≫ (cellH d I).hom ▷ ε_t` — the exact analogue of (L)
(`IsModif (transport HWZ) (transport HWPi) (cellH d I).hom (cellH d Z).hom`) with the unit removal in place of the sink's transport.

## Proof (natural language, complete)
A ladder of fourteen rungs, exactly as `XiCoreL_S1Ladder` (`XiCoreL_S1LadderRungs`) with `Word.eraseNat` in place of `Word.transport`:
1. Paste along the factors: `IsModif.trans'` over the fourteen factors of `xcLS1_cellH d I` (each `xcLS1_cellH_k d I` is `rebrConj (A.fill I)
   (C.fill I) (ctxIso (pre.fill I) η (post.fill I)) h₁ h₂`), and `rebr HWZe HWPie` split along the erased stations by `rebr_trans`
   (`Word.erase` of a station is the station's letters erased, `(w.erase).braids` by `simp only [Word.erase, …]`).
2. The `rebr` rungs: the bookkeeping cell commutes with the unit removal, `ε_s ◁ (rebr (w₁.fill I) (w₂.fill I) h).hom ≫ (eraseNat w₂).hom
   = (eraseNat w₁).hom ≫ (rebr w₁.erase w₂.erase h').hom ▷ ε_t` — the analogue of `rebr_transport` (`rebr_eraseNat`, to be stated with the
   bookkeeping node `lem_3_fold_braid_compat_assoc_bookkeeping` as `rebr_transport` is; all cells are coherence cells of the free
   braided monoidal bicategory on the strands, `Cell.eval_unique`).
3. The context: `Word.eraseNat (pre.comp (ws.comp post))` IS `compNat (eraseNat pre) (compNat (eraseNat ws) (eraseNat post))` by
   definition, so `IsModif.compNat_left/right` reduce the `ctxIso` factor to the atom square, as `xcLS1_ladder_rung` does; the `tlW`/`trW`
   wrappers: `eraseNat (whiskerL P ws)` is `whiskerNatLeft P.eraseHom (eraseNat ws)` (`Word.glueLNat`, `P` without hole) — `IsModif.map₂
   (tensorFun B) (IsModif.prod (IsModif.id …) h)` as `xcLS1_ladder_tlW` — or the `lunitNat` square when `P` is the hole (`u ◁ s_k` in
   `xcLS1_HWPi`): the modification axiom of `lunitNat` in the 2-cell (`lunitNat_natural`).
4. The atom squares at the unit filling. (a) Letters with the unit strand INSIDE a bundle (`⟦(1 9)▷(𝟙 7)⟧`, `⟦(𝟙 7 4)▷3⟧`, …): the erase
   square is `braidNat (…) (lunit …)` resp. `braidNat (lunit …) (…)` (`Word.braidENat`, the unit strand not alone) and the chain's
   `hexSVar₁W`/`hexRVar₁W` split at `I` is `hexSVar₁_isModif`/`hexRVar₁_isModif` at the unitor: `braidNat_lunit` (unit strand in the second
   slot) and `braidNat_lunitFirst` (first slot; BLOCKED, `BraidingNatLunitFirst`). (b) Letters braiding the LONE unit strand (`⟦u▷X⟧`,
   `⟦X▷u⟧` after a split, `s1 = ⟦(1 2)▷u⟧`): the erase square is the braiding-unit cell `braidUnitUIso`/`braidUnitZetaIso`
   (`Word.braidENat`, one factor the lone hole) and the chain's split of the degenerate crossing `braid (X ⊗ Y) I` is
   `braidUnitInvZeta_tensor` (`ζ` at a tensor splits through the hexagon); for the R-form `braid I (Y ⊗ Z)`, `syllepsis_unit_left`
   (`u = ζ` through the syllepsis) carries it to the S-form. (c) The syllepses `nuW I X` (`braid I X ≫ braid X I ≅ 𝟙`): `syllepsis_unit_left`.
   (d) The interchanges `icW'` (`blockInterchange_eq_postNat_idNat`): the tensorator, idle under erasure (`IsModif.postNatSq`,
   `whiskerNatLeft/Right_eq_postNat`).
Edge check: well-typed since `xcLS1_HWZ` and `xcLS1_HWPi` have the same endpoints `s, t` (so the same `ε_s`, `ε_t`) and both are proper
one-hole words (`xcLS1_feHWZp`, `xcLS1_feHWPip`, `rfl`); `s1` erases to identity letters (`Word.braidE false true`, `Word.assocE`), so the
erased stations have the same braidings (`xcLS1_feBrE`).

## Footprint (expected)
Standard axioms plus `sorryAx` through: `braidNat_lunitFirst` (BLOCKED, coord/HUMAN.md Q1), `braidNat_lunit` (through
`braidNat_lunitInv`), `braidUnitInvZeta_tensor`, `syllepsis_unit_left`, and the bookkeeping node (`rebr`,
`threeFoldBraid_quasistrictBookkeeping`, `rebr_transport`/`rebr_eraseNat`). No brick lemma, no sink. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The station `xcLS1_HWZ` is a proper word (no sub-word on the lone hole). -/
theorem xcLS1_feHWZp (d : TwoDualizableData A) : (xcLS1_HWZ d).Proper := Word.proper_of_properB _ rfl
/-- The station `xcLS1_HWPi` is a proper word. -/
theorem xcLS1_feHWPip (d : TwoDualizableData A) : (xcLS1_HWPi d).Proper := Word.proper_of_properB _ rfl
/-- The stations have one hole. -/
theorem xcLS1_feHWZh (d : TwoDualizableData A) : (xcLS1_HWZ d).src.holes ≤ 1 := Obj.holes_le_one _ rfl
theorem xcLS1_feHWPih (d : TwoDualizableData A) : (xcLS1_HWPi d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- The station `xcLS1_HWZ` with the hole erased: G4's fired letters `s2 … s7` of word 45 (up to bracketing). -/
abbrev xcLS1_feHWZe (d : TwoDualizableData A) := (xcLS1_HWZ d).erase (xcLS1_feHWZp d) (xcLS1_feHWZh d)
/-- The station `xcLS1_HWPi` with the hole erased: `s1` erased to identities, then G4's fired letters `s2 … s7`. -/
abbrev xcLS1_feHWPie (d : TwoDualizableData A) := (xcLS1_HWPi d).erase (xcLS1_feHWPip d) (xcLS1_feHWPih d)

/-- The two erased stations have the same braidings. -/
theorem xcLS1_feBrE (d : TwoDualizableData A) : (xcLS1_feHWZe d).braids = (xcLS1_feHWPie d).braids := by
  simp only [xcLS1_feHWZe, xcLS1_feHWPie, Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- **The fired chain is unit bookkeeping (F)**: under the unit removal `ε` (`Obj.eraseHom`), the chain `xcLS1_cellH d I` of the fourteen
degenerate factors at the unit filling is the bookkeeping cell `rebr` between the erased stations (G4's fired letters `s2 … s7`):
`ε_s ◁ (rebr HWZe HWPie).hom ≫ (eraseNat HWPi).hom = (eraseNat HWZ).hom ≫ (cellH d I).hom ▷ ε_t`. Proof and footprint in the module
docstring (fourteen rungs; leaves `braidNat_lunit`, `braidNat_lunitFirst` (BLOCKED), `braidUnitInvZeta_tensor`, `syllepsis_unit_left`,
bookkeeping). -/
theorem xcLS1_firedErase (d : TwoDualizableData A) :
    IsModif (Word.eraseNat (xcLS1_HWZ d) (xcLS1_feHWZp d) (xcLS1_feHWZh d))
      (Word.eraseNat (xcLS1_HWPi d) (xcLS1_feHWPip d) (xcLS1_feHWPih d))
      (rebr (xcLS1_feHWZe d) (xcLS1_feHWPie d) (xcLS1_feBrE d)).hom (xcLS1_cellH d (unitObj B)).hom :=
  xcLS1_fe_congr (IsModif.trans' (xcLS1_fe_piece1 d (xcLS1_feHWZh d)) (IsModif.trans' (xcLS1_fe_piece2 d (xcLS1_feHWZh d))
    (IsModif.trans' (xcLS1_fe_piece3 d (xcLS1_feHWZh d)) (xcLS1_fe_piece4 d (xcLS1_feHWZh d)))))
    (by rw [rebr_hom_trans, rebr_hom_trans, rebr_hom_trans])

end

end TwoDualizableData

end Cattrace

