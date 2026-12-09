import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Hex25RefG

/-! # Block 25 of `gamma1Slot_eq`, the primed middle (`Hex25Mid`)

Proved by G1's worker D (delivery `lean/.sandbox/G1/blk25_middle/Blk25_middle_G1.lean`, md5 `d0cebe9b19ecbb95183d795ad195cb2a`,
2026-10-26) on the statement frozen by G3's worker a0426 (`Blk25_middle_stmt.lean`, md5 `04a2c057f50f6f48a479ca2d76d6a738`):
the frozen header and statements below are byte-identical, the two `sorry`s are replaced by the proofs, and the sections
`Mid`/`Mid2` (suffix `g`) are worker D's. The deliverable is `τ25c'_eq'`; with `τ25ρc'_eq` (`Hex25E5`) it gives the BODIES entry
`τ25c'_eq' d M N P (τ25ρc'_eq d)` of the landed `Hex25Main.τ25c'_eq`. -/

/-! FROZEN (G3 worker a0426, 2026-10-26 15:15Z, for the lead → a G1 worker): **the primed middle of block (25, 1)** — the
REF identification `τ25c'_eq : τ25c' d = τ25' d M N P` of the landed `Hex25Main` (the one `sorry` of the landed Block 25 set,
DAG node `lem_gamma1_slot_eq_block_25_ref_prime`), MODULO the primed regroup end `τ25ρc' d = τ25ρ' d` (E5' step 1, a0426's,
in progress: a hypothesis `hρ` below). The deliverable is the proof of `τ25c'_eq'` below; the BODIES entry for the landed
`τ25c'_eq` is then `τ25c'_eq' d M N P (τ25ρc'_eq d)` once a0426 lands `τ25ρc'_eq`.

**Mirror.** Everything mirrors the landed unprimed proof in `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.Hex25Ref`
(= `lean/.sandbox/G3/g1blk/delivery_25/Hex25Ref.lean`, same text): `τ25c_eq'` (l. 588) = `rw [τ25c_eq_chain]; unfold τ25;
rw [Θ25_eq, compNat_assoc …, col₁25_eq, col₂25_eq, col₃25_eq]; ext; simp only […]; bicategory`, with
`τ25c_eq_chain` (l. 568: `unfold τ25c; rw [τ25L1c_eq, τ25ρc_eq, τ25L1_eq_ρ, τ25ρ_eq_ρ]; simp only [compNat_conj_first,
compNat_conj_last, Iso.trans_assoc]; rw [whiskerLeftIso_whiskerRightIso_exchange_assoc, whiskerLeftIso_whiskerRightIso_exchange]`),
`Θ25_eq` (l. 455: `compNat_assoc'`, `srcBottomPastR_comp` ×2, `squarePaste_whiskerLeft_after`, `compNat_conj_middle`,
`Aux1_eq`, `compNat_conj_last`, `compNat_squarePaste` ×2), `Aux1_eq` (l. 365: the generated `g1eAD25x8Aux1`, a `rebr`, is the
explicit `bigCell` (l. 334) by `rebr_eq_cell`; its cells `TRCcell, absL25cell, cohW25cell, coh₁cell, A₁cell, A₂cell, A₃cell,
κgcell` l. 278–334, with `local notation`s for the words l. 252–275; the columns `A₁25, A₂25, A₃25, κg25'` l. 339–364 are the
cells' `eval`s with concrete type ascriptions), the column identifications `col₁25_eq` (l. 523), `col₂25_eq` (l. 538),
`col₃25_eq` (l. 552) with `A₁25_eq`/`A₂25_eq`/`κg25'_eq` (rfl restatements) and `A₃25_eq` (l. 406, via `ν25`, `A₃25'`,
`pentRev25_eq`), and the REF-end splittings `τ25L1_eq_ρ` (l. 430, `ρ₁25` l. 414) and `τ25ρ_eq_ρ` (l. 448, `ρ₅25` l. 434).

**The primed objects (all landed).** `τ25c'` (`Hex25Pre.lean` l. 282): `whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 A* ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A* ⊗ₘ t25))))
(⊗𝟙 : _ ≅ w25₇g).symm ≪≫ compNat (compNat (compNat (compNat τ25L1c' τ25₂') (srcBottomPastR S (braid Z (A ⊗ W))).symm) τ25₆')
τ25ρc' ≪≫ whiskerRightIso (⊗𝟙 : _ ≅ w25₃g) (…)`, with `t25 = 𝟙 A ⊗ₘ (runitInv A* ≫ (𝟙 A* ⊗ₘ S))`, `Z = A ⊗ A*`, `W = A* ⊗ Z`,
`S = d.evDual`. `τ25'` (`Hex25.lean` l. 67): `(whiskerLeftIso w25₃g ref25g ≪≫ compNat (runitInvNaturality w25₃g)
(compNat (blockInterchange w25₃g S).symm (g1eAD25x10Aux1 d M N P)) ≪≫ whiskerRightIso ref25g.symm w25₇g).symm` with
`w25₃g` (l. 43), `nest25g` (l. 46), `w25₇g` (l. 50), `ref25g` (l. 55), the letters `τ25₂'` (l. 295), `τ25₆'` (l. 209),
`N25` (l. 408), `coh25ρ'` (l. 413, a `rebr`), `τ25ρ'` (l. 447). The primed L1 end is proved: `τ25L1c'_eq : τ25L1c' = τ25L1'`
(`Hex25RefG.lean` l. 169, `τ25L1'` l. 157); its `ref25g`-free part `ρ₁25'` and `τ25L1'_eq_ρ` are below (rfl). The primed
regroup end `τ25ρc' = τ25ρ'` is the hypothesis `hρ`; its `ref25g`-free part `ρ₅25'` and `τ25ρ'_eq_ρ` are below.

**The generated bookkeeping cell** `g1eAD25x10Aux1` (`GridA25.lean` l. 103) is `rebr W₁ W₂ _` with (A* written for `d.dual`,
`▷`/`◁` for `Word.whiskerR`/`whiskerL`, `∘` for `Word.comp`, `a`/`a⁻¹`/`b` for `Word.assoc`/`assocInv`/`braid`):
`rebr (∘ (▷ (∘ (a⁻¹ (A) (A*) (⊗ (A) (⊗ (A*) (⊗ (A) (A*))))) (∘ (b (⊗ (A) (A*)) (⊗ (A) (⊗ (A*) (⊗ (A) (A*))))) (∘ (a (A) (⊗ (A*) (⊗ (A) (A*))) (⊗ (A) (A*))) (◁ (A) (∘ (a (A*) (⊗ (A) (A*)) (⊗ (A) (A*))) (◁ (A*) (a (A) (A*) (⊗ (A) (A*))))))))) (⊗ (A*) (A))) (∘ (a (A) (⊗ (A*) (⊗ (A) (⊗ (A*) (⊗ (A) (A*))))) (⊗ (A*) (A))) (◁ (A) (∘ (a (A*) (⊗ (A) (⊗ (A*) (⊗ (A) (A*)))) (⊗ (A*) (A))) (◁ (A*) (∘ (a (A) (⊗ (A*) (⊗ (A) (A*))) (⊗ (A*) (A))) (◁ (A) (∘ (a (A*) (⊗ (A) (A*)) (⊗ (A*) (A))) (◁ (A*) (a (A) (A*) (⊗ (A*) (A)))))))))))) (∘ (∘ (a (A) (⊗ (A*) (⊗ (A) (⊗ (A*) (⊗ (A) (A*))))) (⊗ (A*) (A))) (◁ (A) (∘ (a (A*) (⊗ (A) (⊗ (A*) (⊗ (A) (A*)))) (⊗ (A*) (A))) (◁ (A*) (∘ (a (A) (⊗ (A*) (⊗ (A) (A*))) (⊗ (A*) (A))) (◁ (A) (∘ (a (A*) (⊗ (A) (A*)) (⊗ (A*) (A))) (◁ (A*) (a (A) (A*) (⊗ (A*) (A))))))))))) (∘ (∘ (∘ (∘ (◁ (A) (◁ (A*) (∘ (◁ (A) (∘ (◁ (A*) (a⁻¹ (A) (A*) (⊗ (A*) (A)))) (a⁻¹ (A*) (⊗ (A) (A*)) (⊗ (A*) (A))))) (a⁻¹ (A) (⊗ (A*) (⊗ (A) (A*))) (⊗ (A*) (A)))))) (a⁻¹ (A) (A*) (⊗ (⊗ (A) (⊗ (A*) (⊗ (A) (A*)))) (⊗ (A*) (A))))) (a⁻¹ (⊗ (A) (A*)) (⊗ (A) (⊗ (A*) (⊗ (A) (A*)))) (⊗ (A*) (A)))) (▷ (b (⊗ (A) (A*)) (⊗ (A) (⊗ (A*) (⊗ (A) (A*))))) (⊗ (A*) (A)))) (∘ (a (⊗ (A) (⊗ (A*) (⊗ (A) (A*)))) (⊗ (A) (A*)) (⊗ (A*) (A))) (∘ (a (A) (⊗ (A*) (⊗ (A) (A*))) (⊗ (⊗ (A) (A*)) (⊗ (A*) (A)))) (◁ (A) (∘ (a (A*) (⊗ (A) (A*)) (⊗ (⊗ (A) (A*)) (⊗ (A*) (A)))) (◁ (A*) (∘ (a (A) (A*) (⊗ (⊗ (A) (A*)) (⊗ (A*) (A)))) (◁ (A) (◁ (A*`
`) (a (A) (A*) (⊗ (A*) (A)))))))))))))`
Compare the unprimed `g1eAD25x8Aux1` (l. 95): the same shape one nesting level up — W₁ = (the crossing block
`a⁻¹ ∘ (b ∘ (a ∘ (A ◁ (a ∘ (A* ◁ a)))))` whiskered by `A* ⊗ A`) ∘ nest25g-word; W₂ = nest25g-word ∘ (L1' ∘ L2' ∘ L3' ∘ L4' ∘
(L5' ∘ (L6' ∘ L7g25-word))). The third crossing letter is now the composite `a ∘ (A ◁ (a ∘ (A* ◁ a)))` (the regroup nest at `Z`),
so the third column `A₃'` of the primed `bigCell'` carries it through `nest25g` (pentagons and `assocNatM`s; its generated
counterpart is `coh25ρ'`, itself a `rebr` — expand it with `rebr_eq_cell` by a Cell of your own as well); `L7g25-word` has the
nest letter `a_{A,A*,T}` inside (`L A (a ∘ (A* ◁ (a ∘ (A ◁ (A* ◁ a)))))`).

**Route.** (1) `τ25c'_eq_chain` as `τ25c_eq_chain` with `τ25L1c'_eq`, `hρ`, `τ25L1'_eq_ρ`, `τ25ρ'_eq_ρ`. (2) `Θ25'_eq`: split
`srcBottomPastR S w25₃g` by `srcBottomPastR_comp` into the three crossing letters (the third a composite; split it further by
`srcBottomPastR_comp` if the columns want it), `g1eAD25x10Aux1 = bigCell'.eval` by `rebr_eq_cell` (as `Aux1_eq`), then
`compNat_squarePaste` ×2 to columns. (3) The column identifications: column 1 (`L1' ∘ L2' ∘ L3'` over `a⁻¹_{A,A*,A⊗W}`) from
`ρ₁25'` and `τ25₂'`; column 2 (the braid) from `srcBottomPastR S (braid …)`; column 3 (`L5' ∘ L6' ∘ L7g25` over the nest
letters at `Z`) from `τ25₆'` and `ρ₅25'` — `ρ₅25'` contains `coh25ρ'` (a `rebr`): write it as an explicit Cell by
`rebr_eq_cell` and match it with the third column's cell. (4) `τ25c'_eq'` as `τ25c_eq'`. Lessons from the unprimed proof:
never `simp` with `Word.eval`/`Obj.eval`; give the column defs concrete type ascriptions (`def A₁25 : <type> := cell.eval`);
make the atoms `def`s (not abbrevs) so that `simp only [tlWhisk_trans, Iso.trans_assoc, …]` does not unfold them; use
`set_option pp.deepTerms true in set_option pp.maxSteps 1000000 in set_option format.width 100000 in` before a theorem to read a
long goal; `bicategory` needs the non-structural atoms in the same order on both sides and never cancels an iso against its
inverse (cancel at the iso level: `whiskerLeftIso_exchange_cancel_assoc`, `whiskerRightIso_symm_self_assoc`, …). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-- The first column of the primed τ-chain without `ref25g` (the REF form `τ25L1'` of the grown pre-crossing end minus its
first factor). -/
def ρ₁25' (d : TwoDualizableData A) :=
α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))))
      (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ⊗ₘ d.evDual)
        (α_ _ _ _ ≪≫ whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A))
          (tensorLeftComp A (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (d.dual ⊗ A))))))) (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≪≫ tlWhisk A (cohW'25 d)))) ≪≫
    (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ (λ_ _).symm

theorem τ25L1'_eq_ρ (d : TwoDualizableData A) :
    τ25L1' d = whiskerRightIso (ref25g d)
      (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ rhoNestInv d (d.dual ⊗ A)) ≫ assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)))) ≪≫
      ρ₁25' d := rfl

/-- The last column of the primed τ-chain without `ref25g`: `τ25ρ'` minus its last factor. -/
def ρ₅25' (d : TwoDualizableData A) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (runitInv (R25₆ d) ≫ (𝟙 (R25₆ d) ⊗ₘ d.evDual)) (coh25ρ' d).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (srcBottomPastR d.evDual (N25 d)).symm (nest25g d) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (N25 d) (α_ _ _ _)

theorem τ25ρ'_eq_ρ (d : TwoDualizableData A) :
    τ25ρ' d = ρ₅25' d ≪≫ whiskerLeftIso (N25 d) (ref25g d).symm := by
  unfold τ25ρ' ρ₅25'
  simp only [Iso.trans_assoc, whiskerLeftIso_trans']

section Mid

variable (d : TwoDualizableData A)

local notation "oA" => Obj.atom A
local notation "oD" => Obj.atom d.dual
local notation "oZ" => Obj.tensor oA oD
local notation "oT" => Obj.tensor oD oA
local notation "oW" => Obj.tensor oD oZ
local notation "oAW" => Obj.tensor oA oW
local notation "oWp" => Obj.tensor oD oAW
local notation "oRp" => Obj.tensor oA oWp
local notation "Wl₁g" => (Word.assocInv oA oD oAW)
local notation "Wl₂g" => (Word.braid oZ oAW)
local notation "Wag" => (Word.assoc oA oW oZ)
local notation "Wv" => (Word.comp (Word.assoc oD oZ oZ) (Word.whiskerL oD (Word.assoc oA oD oZ)))
local notation "WN25" => (Word.whiskerL oA Wv)
local notation "WaRg" => (Word.assoc oA oWp oT)
local notation "WaWg" => (Word.assoc oD oAW oT)
local notation "WaRR" => (Word.assoc oA oW oT)
local notation "Wnn" => (Word.comp (Word.assoc oD oZ oT) (Word.whiskerL oD (Word.assoc oA oD oT)))
local notation "WnestR" => (Word.comp WaRR (Word.whiskerL oA Wnn))
local notation "WnestWg" => (Word.comp WaWg (Word.whiskerL oD WnestR))
local notation "Wnestg" => (Word.comp WaRg (Word.whiskerL oA WnestWg))
local notation "Wrho" => (Word.comp (Word.whiskerL oD (Word.assocInv oA oD oT)) (Word.assocInv oD oZ oT))
local notation "WL1R" => (Word.comp (Word.whiskerL oA Wrho) (Word.assocInv oA oW oT))
local notation "WL1g" => (Word.whiskerL oA (Word.whiskerL oD WL1R))
local notation "WL2g" => (Word.assocInv oA oD (Obj.tensor oAW oT))
local notation "WL3g" => (Word.assocInv oZ oAW oT)
local notation "WL4g" => (Word.whiskerR Wl₂g oT)
local notation "WL5g" => (Word.assoc oAW oZ oT)
local notation "WL6g" => (Word.assoc oA oW (Obj.tensor oZ oT))
local notation "WL7g" => (Word.whiskerL oA (Word.comp (Word.assoc oD oZ (Obj.tensor oZ oT)) (Word.whiskerL oD (Word.comp (Word.assoc oA oD (Obj.tensor oZ oT)) (Word.whiskerL oA (Word.whiskerL oD (Word.assoc oA oD oT)))))))
local notation "Wwgg" => (Word.comp (Word.comp (Word.comp (Word.comp WL1g WL2g) WL3g) WL4g) (Word.comp WL5g (Word.comp WL6g WL7g)))
local notation "Ww3" => (Word.comp (Word.assoc oA (Obj.tensor oW oZ) oT) (Word.whiskerL oA (Word.assoc oW oZ oT)))

/-- `rhoCounit d (A* ⊗ A)` as a formal cell: `Φ ⊙ Φ• ≅ U` by the two associator units. -/
def rhoCounitCell : Cell (Word.comp Wnn Wrho) (Word.id (Obj.tensor oW oT)) :=
  (.trans (.compAssoc (Word.assoc oD oZ oT) (Word.whiskerL oD (Word.assoc oA oD oT)) Wrho) (.trans (.compL (Word.assoc oD oZ oT) (.trans (.symm (.compAssoc (Word.whiskerL oD (Word.assoc oA oD oT)) (Word.whiskerL oD (Word.assocInv oA oD oT)) (Word.assocInv oD oZ oT))) (.trans (.compR (.trans (.whiskerLComp oD (Word.assoc oA oD oT) (Word.assocInv oA oD oT)) (.trans (.whiskerL oD (.symm (.assocUnit oA oD oT))) (.whiskerLId oD (Obj.tensor oZ oT)))) (Word.assocInv oD oZ oT)) (.idComp (Word.assocInv oD oZ oT))))) (.symm (.assocUnit oD oZ oT))))

/-- `absN25` as a formal cell. -/
def absN25cell : Cell (Word.comp (Word.whiskerL oA Wnn) (Word.whiskerL oA Wrho)) (Word.id (Obj.tensor oA (Obj.tensor oW oT))) :=
  (.trans (.whiskerLComp oA Wnn Wrho) (.trans (.whiskerL oA (rhoCounitCell d)) (.whiskerLId oA (Obj.tensor oW oT))))

/-- `cohR25` as a formal cell: the two un-nesting letters of `L1g` absorbed into the level-`R` nest. -/
def cohR25cell : Cell (Word.comp WnestR WL1R) (Word.id (Obj.tensor oAW oT)) :=
  (.trans (.compAssoc WaRR (Word.whiskerL oA Wnn) WL1R) (.trans (.compL WaRR (.trans (.symm (.compAssoc (Word.whiskerL oA Wnn) (Word.whiskerL oA Wrho) (Word.assocInv oA oW oT))) (.trans (.compR (absN25cell d) (Word.assocInv oA oW oT)) (.idComp (Word.assocInv oA oW oT))))) (.symm (.assocUnit oA oW oT))))

/-- `cohW'25` as a formal cell: `U_{A*} ⊗ L1R` absorbed into the level-`W'` nest word. -/
def cohWg25cell : Cell (Word.comp WnestWg (Word.whiskerL oD WL1R)) WaWg :=
  (.trans (.compAssoc WaWg (Word.whiskerL oD WnestR) (Word.whiskerL oD WL1R)) (.trans (.compL WaWg (.trans (.whiskerLComp oD WnestR WL1R) (.trans (.whiskerL oD (cohR25cell d)) (.whiskerLId oD (Obj.tensor oAW oT))))) (.compId WaWg)))

/-- The absorption of `L1g` into the grown nest word, as a formal cell (`coh₁cell` grown). -/
def coh₁g25cell : Cell (Word.comp Wnestg WL1g) (Word.comp WaRg (Word.whiskerL oA WaWg)) :=
  (.trans (.compAssoc WaRg (Word.whiskerL oA WnestWg) WL1g) (.compL WaRg (.trans (.whiskerLComp oA WnestWg (Word.whiskerL oD WL1R)) (.whiskerL oA (cohWg25cell d)))))

/-- The coherence column of the letter `a•_{A,A*,A⊗W}` (letters `L1g ⊙ L2 ⊙ L3`): the reversed pentagon with the units of the two outer nest letters, and the absorption of `L1g`. -/
def A₁g25cell : Cell (Word.comp (Word.whiskerR Wl₁g oT) (Word.id (Obj.tensor (Obj.tensor oZ oAW) oT))) (Word.comp Wnestg (Word.comp WL1g (Word.comp WL2g WL3g))) :=
  (.trans (.compId (Word.whiskerR Wl₁g oT)) (.trans (.symm (.idComp (Word.whiskerR Wl₁g oT))) (.trans (.compR (.assocUnit oA oWp oT) (Word.whiskerR Wl₁g oT)) (.trans (.compAssoc WaRg (Word.assocInv oA oWp oT) (Word.whiskerR Wl₁g oT)) (.trans (.compL WaRg (.symm (.idComp (Word.comp (Word.assocInv oA oWp oT) (Word.whiskerR Wl₁g oT))))) (.trans (.compL WaRg (.compR (.trans (.symm (.whiskerLId oA (Obj.tensor oWp oT))) (.trans (.whiskerL oA (.assocUnit oD oAW oT)) (.symm (.whiskerLComp oA WaWg (Word.assocInv oD oAW oT))))) (Word.comp (Word.assocInv oA oWp oT) (Word.whiskerR Wl₁g oT)))) (.trans (.compL WaRg (.compAssoc (Word.whiskerL oA WaWg) (Word.whiskerL oA (Word.assocInv oD oAW oT)) (Word.comp (Word.assocInv oA oWp oT) (Word.whiskerR Wl₁g oT)))) (.trans (.compL WaRg (.compL (Word.whiskerL oA WaWg) (pentRevCell oA oD oAW oT))) (.trans (.symm (.compAssoc WaRg (Word.whiskerL oA WaWg) (Word.comp WL2g WL3g))) (.trans (.compR (.symm (coh₁g25cell d)) (Word.comp WL2g WL3g)) (.compAssoc Wnestg WL1g (Word.comp WL2g WL3g))))))))))))

/-- The coherence column of the braid letter (`L4`): trivial. -/
def A₂g25cell : Cell (Word.comp WL4g (Word.id (Obj.tensor (Obj.tensor oAW oZ) oT))) (Word.comp (Word.id (Obj.tensor (Obj.tensor oZ oAW) oT)) WL4g) :=
  (.trans (.compId WL4g) (.symm (.idComp WL4g)))

/-- The coherence column of the letter `a_{A,W,Z}` (letters `L5 ⊙ L6`): the pentagonator. -/
def A₃ag25cell : Cell (Word.comp (Word.whiskerR Wag oT) Ww3) (Word.comp (Word.id (Obj.tensor (Obj.tensor oAW oZ) oT)) (Word.comp WL5g WL6g)) :=
  (.trans (.pentagon oA oW oZ oT) (.symm (.idComp (Word.comp WL5g WL6g))))

/-- `coh25ρ'` as a formal cell: `U_A ⊗ Φ_Z` (tensored with `U_T`) carried through the grown nest word by the naturality of `a` in its middle argument and two pentagonators (the coherence column of the letter `N25`, letter `L7g`). -/
def coh25ρgcell : Cell (Word.comp (Word.whiskerR WN25 oT) Wnestg) (Word.comp Ww3 WL7g) :=
  (.trans (.symm (.compAssoc (Word.whiskerR WN25 oT) WaRg (Word.whiskerL oA WnestWg))) (.trans (.compR (.assocNatM oA Wv oT) (Word.whiskerL oA WnestWg)) (.trans (.compAssoc (Word.assoc oA (Obj.tensor oW oZ) oT) (Word.whiskerL oA (Word.whiskerR Wv oT)) (Word.whiskerL oA WnestWg)) (.trans (.compL (Word.assoc oA (Obj.tensor oW oZ) oT) (.trans (.whiskerLComp oA (Word.whiskerR Wv oT) WnestWg) (.whiskerL oA (.trans (.compR (.symm (.whiskerRComp (Word.assoc oD oZ oZ) (Word.whiskerL oD (Word.assoc oA oD oZ)) oT)) WnestWg) (.trans (.compAssoc (Word.whiskerR (Word.assoc oD oZ oZ) oT) (Word.whiskerR (Word.whiskerL oD (Word.assoc oA oD oZ)) oT) WnestWg) (.trans (.compL (Word.whiskerR (Word.assoc oD oZ oZ) oT) (.symm (.compAssoc (Word.whiskerR (Word.whiskerL oD (Word.assoc oA oD oZ)) oT) WaWg (Word.whiskerL oD WnestR)))) (.trans (.compL (Word.whiskerR (Word.assoc oD oZ oZ) oT) (.compR (.assocNatM oD (Word.assoc oA oD oZ) oT) (Word.whiskerL oD WnestR))) (.trans (.compL (Word.whiskerR (Word.assoc oD oZ oZ) oT) (.compAssoc (Word.assoc oD (Obj.tensor oZ oZ) oT) (Word.whiskerL oD (Word.whiskerR (Word.assoc oA oD oZ) oT)) (Word.whiskerL oD WnestR))) (.trans (.compL (Word.whiskerR (Word.assoc oD oZ oZ) oT) (.compL (Word.assoc oD (Obj.tensor oZ oZ) oT) (.trans (.whiskerLComp oD (Word.whiskerR (Word.assoc oA oD oZ) oT) WnestR) (.whiskerL oD (.trans (.compL (Word.whiskerR (Word.assoc oA oD oZ) oT) (.compL WaRR (.symm (.whiskerLComp oA (Word.assoc oD oZ oT) (Word.whiskerL oD (Word.assoc oA oD oT)))))) (.trans (.compL (Word.whiskerR (Word.assoc oA oD oZ) oT) (.symm (.compAssoc WaRR (Word.whiskerL oA (Word.assoc oD oZ oT)) (Word.whiskerL oA (Word.whiskerL oD (Word.assoc oA oD oT)))))) (.trans (.symm (.compAssoc (Word.whiskerR (Word.assoc oA oD oZ) oT) (Word.comp WaRR (Word.whiskerL oA (Word.assoc oD oZ oT))) (Word.whiskerL oA (Word.whiskerL oD (Word.assoc oA oD oT))))) (.trans (.compR (.pentagon oA oD oZ oT) (Word.whiskerL oA (Word.whiskerL oD (Word.assoc oA oD oT)))) (.compAssoc (Word.assoc oZ oZ oT) (Word.assoc oA oD (Obj.tensor oZ oT)) (Word.whiskerL oA (Word.whiskerL oD (Word.assoc oA oD oT)))))))))))) (.trans (.compL (Word.whiskerR (Word.assoc oD oZ oZ) oT) (.compL (Word.assoc oD (Obj.tensor oZ oZ) oT) (.symm (.whiskerLComp oD (Word.assoc oZ oZ oT) (Word.comp (Word.assoc oA oD (Obj.tensor oZ oT)) (Word.whiskerL oA (Word.whiskerL oD (Word.assoc oA oD oT)))))))) (.trans (.compL (Word.whiskerR (Word.assoc oD oZ oZ) oT) (.symm (.compAssoc (Word.assoc oD (Obj.tensor oZ oZ) oT) (Word.whiskerL oD (Word.assoc oZ oZ oT)) (Word.whiskerL oD (Word.comp (Word.assoc oA oD (Obj.tensor oZ oT)) (Word.whiskerL oA (Word.whiskerL oD (Word.assoc oA oD oT)))))))) (.trans (.symm (.compAssoc (Word.whiskerR (Word.assoc oD oZ oZ) oT) (Word.comp (Word.assoc oD (Obj.tensor oZ oZ) oT) (Word.whiskerL oD (Word.assoc oZ oZ oT))) (Word.whiskerL oD (Word.comp (Word.assoc oA oD (Obj.tensor oZ oT)) (Word.whiskerL oA (Word.whiskerL oD (Word.assoc oA oD oT))))))) (.trans (.compR (.pentagon oD oZ oZ oT) (Word.whiskerL oD (Word.comp (Word.assoc oA oD (Obj.tensor oZ oT)) (Word.whiskerL oA (Word.whiskerL oD (Word.assoc oA oD oT)))))) (.compAssoc (Word.assoc oW oZ oT) (Word.assoc oD oZ (Obj.tensor oZ oT)) (Word.whiskerL oD (Word.comp (Word.assoc oA oD (Obj.tensor oZ oT)) (Word.whiskerL oA (Word.whiskerL oD (Word.assoc oA oD oT))))))))))))))))))) (.trans (.compL (Word.assoc oA (Obj.tensor oW oZ) oT) (.symm (.whiskerLComp oA (Word.assoc oW oZ oT) (Word.comp (Word.assoc oD oZ (Obj.tensor oZ oT)) (Word.whiskerL oD (Word.comp (Word.assoc oA oD (Obj.tensor oZ oT)) (Word.whiskerL oA (Word.whiskerL oD (Word.assoc oA oD oT))))))))) (.symm (.compAssoc (Word.assoc oA (Obj.tensor oW oZ) oT) (Word.whiskerL oA (Word.assoc oW oZ oT)) WL7g)))))))

/-- The re-association of the generated letters into the grouping of the four columns. -/
def κggcell : Cell (Word.comp (Word.comp WL1g (Word.comp WL2g WL3g)) (Word.comp WL4g (Word.comp (Word.comp WL5g WL6g) WL7g))) Wwgg :=
  (.trans (.compL (Word.comp WL1g (Word.comp WL2g WL3g)) (.compL WL4g (.compAssoc WL5g WL6g WL7g))) (.trans (.symm (.compAssoc (Word.comp WL1g (Word.comp WL2g WL3g)) WL4g (Word.comp WL5g (Word.comp WL6g WL7g)))) (.compR (.compR (.symm (.compAssoc WL1g WL2g WL3g)) WL4g) (Word.comp WL5g (Word.comp WL6g WL7g)))))

/-- The splitting of `w25₃g ⊗ U_T` into its four letters, as a formal cell. -/
def TRCgcell : Cell (Word.comp (Word.whiskerR Wl₁g oT) (Word.comp WL4g (Word.comp (Word.whiskerR Wag oT) (Word.whiskerR WN25 oT)))) (Word.whiskerR (Word.comp Wl₁g (Word.comp Wl₂g (Word.comp Wag WN25))) oT) :=
  (.trans (.compL (Word.whiskerR Wl₁g oT) (.compL WL4g (.whiskerRComp Wag WN25 oT))) (.trans (.compL (Word.whiskerR Wl₁g oT) (.whiskerRComp Wl₂g (Word.comp Wag WN25) oT)) (.whiskerRComp Wl₁g (Word.comp Wl₂g (Word.comp Wag WN25)) oT)))

/-- The bookkeeping cell `g1eAD25x10Aux1` as a formal cell: split the word, paste the four columns, regroup the letters. -/
def bigCellg : Cell (Word.comp (Word.whiskerR (Word.comp Wl₁g (Word.comp Wl₂g (Word.comp Wag WN25))) oT) Wnestg) (Word.comp Wnestg Wwgg) :=
  (.trans (.compR (.symm (TRCgcell d)) Wnestg) (.trans (Cell.sPaste (A₁g25cell d) (Cell.sPaste (A₂g25cell d) (Cell.sPaste (A₃ag25cell d) (coh25ρgcell d)))) (.compL Wnestg (κggcell d))))

/-- `rhoCounitCell` as a 2-cell, with its type read on the 1-cells of the block. -/
def rhoCounitc : (((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))) ≫ (rhoNestInv d (d.dual ⊗ A))) ≅ (𝟙 ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A))) :=
  (rhoCounitCell d).eval

/-- `absN25cell` as a 2-cell, with its type read on the 1-cells of the block. -/
def absN25c : ((𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ≫ (𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A)))) ≅ (𝟙 (A ⊗ ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)))) :=
  (absN25cell d).eval

/-- `cohR25cell` as a 2-cell, with its type read on the 1-cells of the block. -/
def cohR25c : (((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)))) ≅ (𝟙 ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A))) :=
  (cohR25cell d).eval

/-- `cohWg25cell` as a 2-cell, with its type read on the 1-cells of the block. -/
def cohWg25c : (((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) ≫ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≅ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) :=
  (cohWg25cell d).eval

/-- `coh₁g25cell` as a 2-cell, with its type read on the 1-cells of the block. -/
def coh₁g25c : (((assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)))))) ≅ ((assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)))) :=
  (coh₁g25cell d).eval

/-- `A₁g25cell` as a 2-cell, with its type read on the 1-cells of the block. -/
def A₁g25 : (((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ (d.dual ⊗ A)))) ≅ (((assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ ((assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))))) :=
  (A₁g25cell d).eval

/-- `A₂g25cell` as a 2-cell, with its type read on the 1-cells of the block. -/
def A₂g25 : (((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (𝟙 (((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)))) ≅ ((𝟙 (((A ⊗ d.dual) ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) :=
  (A₂g25cell d).eval

/-- `A₃ag25cell` as a 2-cell, with its type read on the 1-cells of the block. -/
def A₃ag25 : (((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ (assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A))))) ≅ ((𝟙 (((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))))) :=
  (A₃ag25cell d).eval

/-- `coh25ρgcell` as a 2-cell, with its type read on the 1-cells of the block. -/
def A₃bg25 : (((𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≅ (((assoc A ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ (assoc (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))) :=
  (coh25ρgcell d).eval

/-- `κggcell` as a 2-cell, with its type read on the 1-cells of the block. -/
def κgg25 : (((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ ((assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)))) ≫ (((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≅ (((((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A)))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≫ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) :=
  (κggcell d).eval

/-- `TRCgcell` as a 2-cell, with its type read on the 1-cells of the block. -/
def TRCg25 : (((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ (((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ⊗ₘ 𝟙 (d.dual ⊗ A)) ≫ ((𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))) ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≅ (((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))))) ⊗ₘ 𝟙 (d.dual ⊗ A)) :=
  (TRCgcell d).eval

/-- `rhoCounitc` written out (the eval of its cell, generator by generator). -/
theorem rhoCounitc_eq : rhoCounitc d = ((α_ (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) (rhoNestInv d (d.dual ⊗ A))) ≪≫ ((whiskerLeftIso (assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ((α_ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))) (𝟙 d.dual ⊗ₘ (assocInv A d.dual (d.dual ⊗ A))) (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))).symm ≪≫ ((whiskerRightIso ((tensorLeftComp d.dual (assoc A d.dual (d.dual ⊗ A)) (assocInv A d.dual (d.dual ⊗ A))) ≪≫ ((tlWhisk d.dual (assocUnit A d.dual (d.dual ⊗ A)).symm) ≪≫ ((tensorFun B).mapId (d.dual, ((A ⊗ d.dual) ⊗ (d.dual ⊗ A)))))) (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A))) ≪≫ (λ_ (assocInv d.dual (A ⊗ d.dual) (d.dual ⊗ A)))))) ≪≫ (assocUnit d.dual (A ⊗ d.dual) (d.dual ⊗ A)).symm)) := rfl

/-- `absN25c` written out (the eval of its cell, generator by generator). -/
theorem absN25c_eq : absN25c d = ((tensorLeftComp A ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))) (rhoNestInv d (d.dual ⊗ A))) ≪≫ ((tlWhisk A (rhoCounitc d)) ≪≫ ((tensorFun B).mapId (A, ((d.dual ⊗ (A ⊗ d.dual)) ⊗ (d.dual ⊗ A)))))) := rfl

/-- `cohR25c` written out (the eval of its cell, generator by generator). -/
theorem cohR25c_eq : cohR25c d = ((α_ (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)))) ≪≫ ((whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ((α_ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))) (𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))).symm ≪≫ ((whiskerRightIso (absN25c d) (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))) ≪≫ (λ_ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)))))) ≪≫ (assocUnit A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)).symm)) := rfl

/-- `cohWg25c` written out (the eval of its cell, generator by generator). -/
theorem cohWg25c_eq : cohWg25c d = ((α_ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))) (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≪≫ ((whiskerLeftIso (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ((tensorLeftComp d.dual ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))) ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)))) ≪≫ ((tlWhisk d.dual (cohR25c d)) ≪≫ ((tensorFun B).mapId (d.dual, ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A))))))) ≪≫ (ρ_ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))))) := rfl

/-- `coh₁g25c` written out (the eval of its cell, generator by generator). -/
theorem coh₁g25c_eq : coh₁g25c d = ((α_ (assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)))))) ≪≫ (whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ((tensorLeftComp A ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))) (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≪≫ (tlWhisk A (cohWg25c d))))) := rfl

/-- `A₁g25` written out (the eval of its cell, generator by generator). -/
theorem A₁g25_eq : A₁g25 d = ((ρ_ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≪≫ ((λ_ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))).symm ≪≫ ((whiskerRightIso (assocUnit A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≪≫ ((α_ (assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) (assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≪≫ ((whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) (λ_ ((assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)))).symm) ≪≫ ((whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) (whiskerRightIso (((tensorFun B).mapId (A, ((d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ (d.dual ⊗ A)))).symm ≪≫ ((tlWhisk A (assocUnit d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ≪≫ (tensorLeftComp A (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) (assocInv d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))).symm)) ((assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≪≫ ((whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) (α_ (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) (𝟙 A ⊗ₘ (assocInv d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ((assocInv A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫ ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))))) ≪≫ ((whiskerLeftIso (assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) (whiskerLeftIso (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) (pentRev A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)))) ≪≫ ((α_ (assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))) ((assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)))).symm ≪≫ ((whiskerRightIso (coh₁g25c d).symm ((assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)))) ≪≫ (α_ ((assoc A (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A)))))))))) (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ((assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)))))))))))))) := rfl

/-- `A₂g25` written out (the eval of its cell, generator by generator). -/
theorem A₂g25_eq : A₂g25 d = ((ρ_ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ≪≫ (λ_ ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))).symm) := rfl

/-- `A₃ag25` written out (the eval of its cell, generator by generator). -/
theorem A₃ag25_eq : A₃ag25 d = ((pentagonator A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual) (d.dual ⊗ A)) ≪≫ (λ_ ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ (assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))))).symm) := rfl

/-- `κgg25` written out (the eval of its cell, generator by generator). -/
theorem κgg25_eq : κgg25 d = ((whiskerLeftIso ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ ((assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)))) (whiskerLeftIso ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) (α_ (assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) (assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))) ≪≫ ((α_ ((𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) ≫ ((assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A))) ≫ (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A)))) ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))).symm ≪≫ (whiskerRightIso (whiskerRightIso (α_ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((𝟙 A ⊗ₘ (rhoNestInv d (d.dual ⊗ A))) ≫ (assocInv A (d.dual ⊗ (A ⊗ d.dual)) (d.dual ⊗ A))))) (assocInv A d.dual ((A ⊗ (d.dual ⊗ (A ⊗ d.dual))) ⊗ (d.dual ⊗ A))) (assocInv (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (d.dual ⊗ A))).symm ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A))) ((assoc (A ⊗ (d.dual ⊗ (A ⊗ d.dual))) (A ⊗ d.dual) (d.dual ⊗ A)) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 d.dual ⊗ₘ ((assoc A d.dual ((A ⊗ d.dual) ⊗ (d.dual ⊗ A))) ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (assoc A d.dual (d.dual ⊗ A))))))))))))) := rfl

/-- `TRCg25` written out (the eval of its cell, generator by generator). -/
theorem TRCg25_eq : TRCg25 d = ((whiskerLeftIso ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) (whiskerLeftIso ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) (tensorRightComp (assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))) (d.dual ⊗ A)))) ≪≫ ((whiskerLeftIso ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) (tensorRightComp (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))) (d.dual ⊗ A))) ≪≫ (tensorRightComp (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))) (d.dual ⊗ A)))) := rfl

end Mid


section Mid2

variable (d : TwoDualizableData A)

/-- **`coh25ρ'` decomposed** (coherence, `rebr_eq_cell` with `coh25ρgcell`): `U_A ⊗ Φ_Z` carried through the grown nest
word by the naturality of `a` in its middle argument and two pentagonators. -/
theorem coh25ρ'_eq : coh25ρ' d = A₃bg25 d :=
  rebr_eq_cell (coh25ρgcell d) _

/-- **`g1eAD25x10Aux1` decomposed** (coherence, `rebr_eq_cell` with `bigCellg`): split `w25₃g ⊗ U_T` into its four letters,
paste the four coherence columns, regroup the generated letters. -/
theorem Aux1g_eq (M N P : A ⟶ A) :
    g1eAD25x10Aux1 d M N P =
      whiskerRightIso (((whiskerLeftIso ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) (whiskerLeftIso ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) (tensorRightComp (assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))) (d.dual ⊗ A)))) ≪≫ ((whiskerLeftIso ((assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ⊗ₘ 𝟙 (d.dual ⊗ A)) (tensorRightComp (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual)))))) (d.dual ⊗ A))) ≪≫ (tensorRightComp (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ((braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) ≫ ((assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual)) ≫ (𝟙 A ⊗ₘ ((assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual)) ≫ (𝟙 d.dual ⊗ₘ (assoc A d.dual (A ⊗ d.dual))))))) (d.dual ⊗ A))))).symm (nest25g d) ≪≫
        squarePaste (A₁g25 d) (squarePaste (A₂g25 d) (squarePaste (A₃ag25 d) (A₃bg25 d))) ≪≫
        whiskerLeftIso (nest25g d) (κgg25 d) := by
  unfold g1eAD25x10Aux1
  exact rebr_eq_cell (bigCellg d) _

/-- `rhoCounit` at `A* ⊗ A` is its formal cell (the coherence composition `≪⊗≫` unfolded). -/
theorem rhoCounit_eq : rhoCounit d (d.dual ⊗ A) = rhoCounitc d := by
  rw [rhoCounitc_eq]
  ext
  simp only [rhoCounit, bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp,
    comp_whiskerRight]
  bicategory

/-- `absN25` is its formal cell. -/
theorem absN25_eq : absN25 d = absN25c d := by
  rw [absN25c_eq, ← rhoCounit_eq]
  rfl

/-- `cohR25` is its formal cell. -/
theorem cohR25_eq : cohR25 d = cohR25c d := by
  rw [cohR25c_eq, ← absN25_eq]
  rfl

/-- `cohW'25` is its formal cell. -/
theorem cohWg25_eq : cohW'25 d = cohWg25c d := by
  rw [cohWg25c_eq, ← cohR25_eq]
  rfl

/-- **The un-nested carry decomposed into its four columns** (the grown twin of `Θ25_eq`): the carry of `w25₃g` split at
its four letters by `srcBottomPastR_comp`, the bookkeeping cell by `Aux1g_eq`, pasted column by column. -/
theorem Θ25g_eq (M N P : A ⟶ A) :
    compNat (runitInvNaturality (w25₃g d))
        (compNat (blockInterchange (w25₃g d) d.evDual).symm (g1eAD25x10Aux1 d M N P)) =
      whiskerLeftIso (w25₃g d) (α_ _ _ _).symm ≪≫
        (squarePaste (compNat (srcBottomPastR d.evDual (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) (A₁g25 d))
          (squarePaste (compNat (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) (A₂g25 d))
            (squarePaste (compNat (srcBottomPastR d.evDual (assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual))) (A₃ag25 d))
              (compNat (srcBottomPastR d.evDual (𝟙 A ⊗ₘ (assoc d.dual (A ⊗ d.dual) (A ⊗ d.dual) ≫ (𝟙 d.dual ⊗ₘ assoc A d.dual (A ⊗ d.dual))))) (A₃bg25 d)))) ≪≫
          whiskerLeftIso ((runitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫ (𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ⊗ₘ d.evDual)) ≫ nest25g d) (κgg25 d)) ≪≫
        whiskerRightIso (α_ _ _ _) (w25₇g d) := by
  rw [compNat_assoc']
  change whiskerLeftIso _ _ ≪≫ compNat (srcBottomPastR d.evDual (w25₃g d)) _ ≪≫ whiskerRightIso _ _ = _
  rw [srcBottomPastR_comp, srcBottomPastR_comp, srcBottomPastR_comp, squarePaste_whiskerLeft_after,
    squarePaste_whiskerLeft_after, squarePaste_whiskerLeft_after]
  simp only [Iso.trans_assoc]
  rw [← whiskerLeftIso_trans', ← whiskerLeftIso_trans', compNat_conj_middle, Aux1g_eq, whiskerRightIso_self_symm_assoc,
    compNat_conj_last, compNat_squarePaste, compNat_squarePaste, compNat_squarePaste]
  simp only [Iso.trans_assoc]

/-- **Column 1** (`L1g ⊙ L2 ⊙ L3` over `a•_{A,A*,A⊗W}`): the τ-chain's first two columns are the carry of `a•` pasted with
the coherence column `A₁g25`. -/
theorem col₁g25_eq :
    compNat (ρ₁25' d) (τ25₂' d) =
      whiskerRightIso (α_ _ _ _).symm _ ≪≫
        squarePaste (srcBottomPastR d.evDual (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm (A₁g25 d).symm ≪≫
        whiskerLeftIso (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (ρ_ _) ≪≫
        whiskerRightIso (λ_ (assocInv A d.dual (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm _ := by
  rw [A₁g25_eq]
  ext
  simp only [compNat, squarePaste, ρ₁25', τ25₂', θ25₁, θ25₂, η25₂, cohWg25_eq, coh₁g25c_eq,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.trans_symm, Iso.symm_symm_eq,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Category.assoc,
    whiskerLeft_comp, comp_whiskerRight]
  bicategory

/-- **Column 2** (`L4` over the braid): the carry alone. -/
theorem col₂g25_eq :
    (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm =
      whiskerRightIso (ρ_ _).symm _ ≪≫
        squarePaste (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm (A₂g25 d).symm ≪≫
        whiskerLeftIso (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual)))) (ρ_ _) := by
  rw [A₂g25_eq]
  ext
  simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, Iso.trans_symm, Iso.symm_symm_eq,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  bicategory

/-- **Column 3** (`L5 ⊙ L6` over `a_{A,W,Z}`): the τ-chain's letter `τ25₆'` is the carry of `a` pasted with the pentagonator
column. -/
theorem col₃ag25_eq :
    τ25₆' d =
      whiskerRightIso (ρ_ _).symm _ ≪≫
        squarePaste (srcBottomPastR d.evDual (assoc A (d.dual ⊗ (A ⊗ d.dual)) (A ⊗ d.dual))).symm (A₃ag25 d).symm := by
  rw [A₃ag25_eq]
  ext
  simp only [squarePaste, τ25₆', Iso.trans_hom, Iso.symm_hom, Iso.trans_symm, Iso.symm_symm_eq,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  bicategory

/-- **Column 4** (`L7g` over `N25 = U_A ⊗ Φ_Z`): `ρ₅25'` is the carry of `N25` pasted with `coh25ρ'`. -/
theorem col₃bg25_eq :
    ρ₅25' d = squarePaste (srcBottomPastR d.evDual (N25 d)).symm (A₃bg25 d).symm ≪≫ whiskerLeftIso (N25 d) (α_ _ _ _) := by
  unfold ρ₅25'
  rw [coh25ρ'_eq]
  simp only [squarePaste, Iso.trans_assoc]

end Mid2

/-- **The pasted grown slot event with both ends in REF form**: `ref25g` pulled out to the edges (the twin of
`τ25c_eq_chain`), given the primed regroup end. -/
theorem τ25c'_eq_chain (d : TwoDualizableData A) (hρ : τ25ρc' d = τ25ρ' d) :
    τ25c' d =
      whiskerRightIso (ref25g d) (w25₇g d) ≪≫
        whiskerLeftIso (runitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫
            ((𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ⊗ₘ d.evDual) ≫ nest25g d))
          (⊗𝟙 : _ ≅ w25₇g d).symm ≪≫
        compNat (compNat (compNat (compNat (ρ₁25' d) (τ25₂' d))
          (srcBottomPastR d.evDual (braid (A ⊗ d.dual) (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))).symm) (τ25₆' d)) (ρ₅25' d) ≪≫
        whiskerRightIso (⊗𝟙 : _ ≅ w25₃g d)
          (runitInv (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ≫
            ((𝟙 (A ⊗ (d.dual ⊗ (A ⊗ (d.dual ⊗ (A ⊗ d.dual))))) ⊗ₘ d.evDual) ≫ nest25g d)) ≪≫
        whiskerLeftIso (w25₃g d) (ref25g d).symm := by
  unfold τ25c'
  rw [τ25L1c'_eq, hρ, τ25L1'_eq_ρ, τ25ρ'_eq_ρ]
  simp only [compNat_conj_first, compNat_conj_last, Iso.trans_assoc]
  rw [whiskerLeftIso_whiskerRightIso_exchange_assoc, whiskerLeftIso_whiskerRightIso_exchange]


/-- **The REF identification of the grown (W₇-side) slot event**, given the primed regroup end: the deliverable. -/
theorem τ25c'_eq' (d : TwoDualizableData A) (M N P : A ⟶ A) (hρ : τ25ρc' d = τ25ρ' d) :
    τ25c' d = τ25' d M N P := by
  rw [τ25c'_eq_chain d hρ]
  unfold τ25'
  rw [Θ25g_eq, col₁g25_eq, col₂g25_eq, col₃ag25_eq, col₃bg25_eq]
  ext
  simp only [compNat, squarePaste, κgg25_eq, N25, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory


end

end Cattrace.TwoDualizableData
