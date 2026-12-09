import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.BridgeB39p4
import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink
import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiCoreL_S1FiredErase

/-! # `XiCoreL_S1Transport.Defs`: the transport of the sink along the carried segment — definitions

DEFINITIONS MODULE (G2 worker a652, 2026-10-27 05:45Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Defs`; no
`sorry`; four bookkeeping theorems `xcLS1_tBr*` proved by `simp`; helpers `xcLS1_t`). The definitions of the statements (T) `xcLS1_transport`
(`XiCoreL_S1Transport`) and (U) `xcLS1_unitSide` (`XiCoreL_S1UnitSide`), pieces of the Tail of the s1 identity (`XiCoreL_S1Id_Tail`): G4's
carry moves 40–45 (the sink `C*_7 = d.coevDual` carried back across `s7 … s2`) and 46–52 (the slide creating `s1`, the sink carried forward
past `s2 … s7`) are `Word.transport d.coevDual` of the hole-word stations `xcLS1_HWZ d` (read backwards) and `xcLS1_HWPi d` (read forwards),
between bridges. Everything here is a definition; the content is in the two statements and in (F) `XiCoreL_S1FiredErase`.

## The segments
G4's words are right-nested composites `f₁ ≫ (f₂ ≫ (… ≫ f₂₃))`; the moves act on factors 12–18 (word 39: `s2^Z … s7`, `C7`; word 45: `C7`
at strands 3–4, `s2 … s7`; word 50: `s1^Z`, `(U ⊗ s2) … (U ⊗ s7)`, `C7`, factors 12–19) under the eleven prefix factors `Cc E8 C1 Eb C5 M N P
G2a G2b G1` and over the tail `E6 s8 Ca Ed C2` (the same in the three words). `xcLS1_tW39`, `xcLS1_tW45`, `xcLS1_tW50` are the braid letters
of the three segments as `Word`s (ten, eight, ten strands) in G4's bracketing, generated from the factor texts (`gen_words.py`; `eval`
definitionally the factors); the segments as 1-cells are `xcLS1_tSeg39 = tW39.eval ≫ sinkAtF F X`, `xcLS1_tSeg45 = (U ⊗ (U ⊗ sinkAtF F Y))
≫ tW45.eval`, `xcLS1_tSeg50 = tW50.eval ≫ sinkAtF F X`, and `xcLS1_tSegOf₃₉`/`xcLS1_tSegOf₄₅` whisker a cell on a segment into the word
(`xcLS1_tReg₂ … ₈` regroup the right-nested composite; the shape of `xcLS1_whiskerOf`).

## The bridges
* (a) bracketing: the hole-word stations with the pair's two strands substituted for the hole, `xcLS1_tHWZσ = ((HWZ).subst (A ⊗ A*)).fill I`,
  are words on the ten strands whose `eval` is DEFINITIONALLY `((HWZ).fill (A ⊗ A*)).eval` (`Obj.eval_fill_subst` holds by `rfl` on the
  concrete words), so `Word.transport d.coevDual (xcLS1_HWZ d)` composes with `rebr`s on the substituted words. G4 writes the ten strands
  right-nested and groups the pair only inside the sink's letter (`sinkAtF F X = a•_{A,A*,X} ≫ (F ⊗ U_X) ≫ L_X`): the associators of the
  sink letters, `xcLS1_tAIn` (word 45's, under `U_A ⊗ (U_A* ⊗ −)`) and `xcLS1_tAOut` (word 39's and 50's), are the words that take G4's
  bracketing to the hole-word's, and `xcLS1_tBr39/50` (braidings agree) give `rebr (tW39 ⬝ AOut) (AIn ⬝ HWZσ)`, `rebr (AIn ⬝ HWPiσ) (tW50 ⬝ AOut)`.
* (b) the sink's form: `t.hom F ≫ ε_t = (F ⊗ (U ⊗ … ⊗ U)) ≫ ((U_I ⊗ (U ⊗ …)) ≫ L_X)` against G4's `(F ⊗ U_X) ≫ L_X` — the unit constraint
  of `⊗` (`Obj.homIdIso`, `xcLS1_tSinkBr`): `xcLS1_tSinkT` at the tail, `xcLS1_tSinkS` at the head (under `U_A ⊗ (U_A* ⊗ −)`), and
  `xcLS1_tAInMerge` merges word 45's associator back into its sink letter (`tensorLeftComp`).
* (c) the unit strand: the fired stations `(HWZ).fill I`, `(HWPi).fill I` carry the unit object as a strand; `Word.eraseNat`
  (`UnitStrandErase`) is the pseudonaturality of the station at the unit removal `ε`, and `xcLS1_tBr45`, `xcLS1_tBr45'` give the `rebr`s
  between the erased stations (`xcLS1_feHWZe`, `xcLS1_feHWPie`, `XiCoreL_S1FiredErase`) and G4's fired letters `tW45`.

## The cells
`xcLS1_tCell : SEG39 ≅ SEG45` = `a•` regrouped ∘ `rebr(tW39⬝AOut, AIn⬝HWZσ) ▷ sink` ∘ `SinkT⁻¹` ∘ `AIn ◁ (transport HWZ)⁻¹ ▷ ε_t` ∘
`AIn ◁ s.hom F ◁ (eraseNat HWZ)⁻¹` ∘ `AIn ◁ SinkS ▷ HWZe` ∘ `AIn ◁ C7 ◁ rebr(HWZe, tW45)` ∘ `AInMerge ▷ tW45`;
`xcLS1_uCell : SEG45 ≅ SEG50` the mirror image on `xcLS1_HWPi` read forwards (`rebr(tW45, HWPie)`, `eraseNat HWPi`, `transport HWPi`,
`SinkT`, `rebr(AIn⬝HWPiσ, tW50⬝AOut)`). The assembly of the Tail (ad5f's skeleton): `(T) ≫ (U)` has middle `(transport HWZ)⁻¹ ≫ s.hom F ◁
[(eraseNat HWZ)⁻¹ ≫ ε_s ◁ rebr ≫ eraseNat HWPi] ≫ transport HWPi`; (F) turns the bracket into `(cellH d I).hom ▷ ε_t`, (L) turns the
result into `(cellH d (A ⊗ A*)).hom ▷ t.hom F`, and (C) (`Word.subst`/`rebr_subst`, the lifts) identifies `cellH d (A ⊗ A*)` with
`xcLS1_chainLHS`; the two sink bridges and `rebr`s then meet the Tail's `rebr (xcLS1_W39braid d) (xcLS1_WZ …)`, `rebr (xcLS1_WPi …)
(xcLS1_W52braid d)` and `xcLS1_whiskerOf`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

noncomputable section

/-! ### Regrouping a right-nested composite -/

section Regroup
variable {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ e : B}

/-- Regroup `2` factors of a right-nested composite before the rest `R`. -/
def xcLS1_tReg₂ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (R : a₂ ⟶ e) :
    f₁ ≫ (f₂ ≫ R) ≅ (f₁ ≫ (f₂)) ≫ R :=
  (α_ f₁ f₂ R).symm

/-- Regroup `3` factors of a right-nested composite before the rest `R`. -/
def xcLS1_tReg₃ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (R : a₃ ⟶ e) :
    f₁ ≫ (f₂ ≫ (f₃ ≫ R)) ≅ (f₁ ≫ (f₂ ≫ (f₃))) ≫ R :=
  whiskerLeftIso f₁ (xcLS1_tReg₂ f₂ f₃ R) ≪≫ (α_ _ _ _).symm

/-- Regroup `4` factors of a right-nested composite before the rest `R`. -/
def xcLS1_tReg₄ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (R : a₄ ⟶ e) :
    f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ R))) ≅ (f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄)))) ≫ R :=
  whiskerLeftIso f₁ (xcLS1_tReg₃ f₂ f₃ f₄ R) ≪≫ (α_ _ _ _).symm

/-- Regroup `5` factors of a right-nested composite before the rest `R`. -/
def xcLS1_tReg₅ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (R : a₅ ⟶ e) :
    f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ R)))) ≅ (f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅))))) ≫ R :=
  whiskerLeftIso f₁ (xcLS1_tReg₄ f₂ f₃ f₄ f₅ R) ≪≫ (α_ _ _ _).symm

/-- Regroup `6` factors of a right-nested composite before the rest `R`. -/
def xcLS1_tReg₆ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆) (R : a₆ ⟶ e) :
    f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ (f₆ ≫ R))))) ≅ (f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ (f₆)))))) ≫ R :=
  whiskerLeftIso f₁ (xcLS1_tReg₅ f₂ f₃ f₄ f₅ f₆ R) ≪≫ (α_ _ _ _).symm

/-- Regroup `7` factors of a right-nested composite before the rest `R`. -/
def xcLS1_tReg₇ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆) (f₇ : a₆ ⟶ a₇) (R : a₇ ⟶ e) :
    f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ (f₆ ≫ (f₇ ≫ R)))))) ≅ (f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ (f₆ ≫ (f₇))))))) ≫ R :=
  whiskerLeftIso f₁ (xcLS1_tReg₆ f₂ f₃ f₄ f₅ f₆ f₇ R) ≪≫ (α_ _ _ _).symm

/-- Regroup `8` factors of a right-nested composite before the rest `R`. -/
def xcLS1_tReg₈ (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆) (f₇ : a₆ ⟶ a₇) (f₈ : a₇ ⟶ a₈) (R : a₈ ⟶ e) :
    f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ (f₆ ≫ (f₇ ≫ (f₈ ≫ R))))))) ≅ (f₁ ≫ (f₂ ≫ (f₃ ≫ (f₄ ≫ (f₅ ≫ (f₆ ≫ (f₇ ≫ (f₈)))))))) ≫ R :=
  whiskerLeftIso f₁ (xcLS1_tReg₇ f₂ f₃ f₄ f₅ f₆ f₇ f₈ R) ≪≫ (α_ _ _ _).symm

end Regroup

/-! ### G4's segments as coherence words -/

/-- G4's letters `s2^Z s3^Z s4^Z s5 s6^Z s7` of word 39 (factors 12–17 of `g1eBCarry39Word39`, the carried segment before the sink) as a coherence word on the ten strands, letter by letter in G4's bracketing; its `eval` is the right-nested composite of the six factors definitionally. -/
abbrev xcLS1_tW39 (d : TwoDualizableData A) :=
  (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))) (Word.assocInv ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.whiskerR (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.comp (Word.assoc ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.assocInv ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))) (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))))))))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.comp (Word.assoc ((Obj.atom A).tensor ((Obj.atom d.dual).tensor (Obj.atom A))) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))))))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor (Obj.atom d.dual)))) (Word.assocInv ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom d.dual))) (Word.whiskerR (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom d.dual))) (Word.comp (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor (Obj.atom d.dual))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))))))))))))))

/-- G4's fired letters `s2 … s7` of word 45 (factors 13–18 of `g1eBCarry39Word45`, after the sink has fired at strands 3–4) as a coherence word on the eight remaining strands; its `eval` is the right-nested composite of the six factors definitionally. -/
abbrev xcLS1_tW45 (d : TwoDualizableData A) :=
  (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.whiskerR (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.assocInv ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))))) (Word.comp (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor (Obj.atom d.dual)))) (Word.assocInv ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom d.dual))) (Word.whiskerR (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom d.dual))) (Word.comp (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor (Obj.atom d.dual))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))))))))))))

/-- G4's letters `s1^Z (U ⊗ s2) … (U ⊗ s7)` of word 50 (factors 12–18 of `gamma1S4Word50`: the slide's crossing `s1 = ⟦(1 2)▷u⟧` and the fired letters under the idle pair) as a coherence word on the ten strands; its `eval` is the right-nested composite of the seven factors definitionally. -/
abbrev xcLS1_tW50 (d : TwoDualizableData A) :=
  (Word.comp (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))) (Word.comp (Word.assoc ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))) (Word.comp (Word.assoc (Obj.atom A) (Obj.atom d.dual) (((Obj.atom A).tensor (Obj.atom d.dual)).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom d.dual) (Obj.atom A) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.whiskerR (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom A) (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.assocInv (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))) (Word.assocInv (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))) (Word.assocInv ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A)))) (Word.comp (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom A) (Word.comp (Word.assoc (Obj.atom d.dual) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.whiskerL (Obj.atom d.dual) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))))))))))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.comp (Word.braid (Obj.atom d.dual) ((Obj.atom d.dual).tensor (Obj.atom A))) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))))))))) (Word.comp (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.assocInv (Obj.atom A) (Obj.atom d.dual) ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.assocInv ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.whiskerR (Word.braid ((Obj.atom A).tensor (Obj.atom d.dual)) (Obj.atom A)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))) (Word.comp (Word.assoc (Obj.atom A) ((Obj.atom A).tensor (Obj.atom d.dual)) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom A) (Obj.atom d.dual) ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))))))) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.comp (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual)))) (Word.assocInv (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor (Obj.atom d.dual)))) (Word.assocInv ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom d.dual))) (Word.whiskerR (Word.braid ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A))) (Obj.atom d.dual))) (Word.comp (Word.assoc ((Obj.atom d.dual).tensor (Obj.atom A)) ((Obj.atom d.dual).tensor (Obj.atom A)) (Obj.atom d.dual)) (Word.comp (Word.assoc (Obj.atom d.dual) (Obj.atom A) (((Obj.atom d.dual).tensor (Obj.atom A)).tensor (Obj.atom d.dual))) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assoc (Obj.atom d.dual) (Obj.atom A) (Obj.atom d.dual))))))))))))))))))

/-! ### The hole-word side -/

/-- The pair `u = (ccA, e8A*) = (A, A*)` as two strands, substituted for the hole. -/
abbrev xcLS1_tPair (d : TwoDualizableData A) : Obj (Option B) := (Obj.atom (some A)).tensor (Obj.atom (some d.dual))

/-- The strands after the pair at the start of the segment, `7 4 3 9 8 10 = A A* A A* A* A`, as the hole-word sees them. -/
abbrev xcLS1_tYh (d : TwoDualizableData A) : Obj (Option B) :=
  (Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor
    ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))

/-- The same strands as a tensor word without hole, `Y`. -/
abbrev xcLS1_tY (d : TwoDualizableData A) : Obj B :=
  (Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))

/-- The strands after the pair at the end of the segment, `A A A* A* A A* A A*`, as the hole-word sees them. -/
abbrev xcLS1_tXh (d : TwoDualizableData A) : Obj (Option B) :=
  (Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor
    ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual))))))))

/-- The same strands as a tensor word without hole, `X` (the object of word 39's sink letter `sinkAtF F X`). -/
abbrev xcLS1_tX (d : TwoDualizableData A) : Obj B :=
  (Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor
    ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual)))))))

/-- The associator of word 45's sink letter, as a word: `U_A ⊗ (U_A* ⊗ a•_{A,A*,Y})`, G4's bracketing of the ten strands to the
hole-word's (the pair grouped). -/
abbrev xcLS1_tAIn (d : TwoDualizableData A) :=
  Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_tY d)))

/-- The associator of word 39's (and word 50's) sink letter, as a word: `a•_{A,A*,X}`. -/
abbrev xcLS1_tAOut (d : TwoDualizableData A) := Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_tX d)

/-- The station `xcLS1_HWZ` with the pair's two strands substituted for the hole: a word on the ten strands whose `eval` is
definitionally that of `(xcLS1_HWZ d).fill (A ⊗ A*)`. -/
abbrev xcLS1_tHWZσ (d : TwoDualizableData A) := ((xcLS1_HWZ d).subst (xcLS1_tPair d)).fill (unitObj B)

/-- The station `xcLS1_HWPi` with the pair's two strands substituted for the hole. -/
abbrev xcLS1_tHWPiσ (d : TwoDualizableData A) := ((xcLS1_HWPi d).subst (xcLS1_tPair d)).fill (unitObj B)

/-! ### The braidings agree -/

theorem xcLS1_tBr39 (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tW39 d) (xcLS1_tAOut d)).braids = (Word.comp (xcLS1_tAIn d) (xcLS1_tHWZσ d)).braids := by
  simp only [xcLS1_tHWZσ, xcLS1_tPair, xcLS1_tY, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLS1_tBr45 (d : TwoDualizableData A) : (xcLS1_feHWZe d).braids = (xcLS1_tW45 d).braids := by
  simp only [xcLS1_feHWZe, Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLS1_tBr45' (d : TwoDualizableData A) : (xcLS1_tW45 d).braids = (xcLS1_feHWPie d).braids := by
  simp only [xcLS1_feHWPie, Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

theorem xcLS1_tBr50 (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tAIn d) (xcLS1_tHWPiσ d)).braids = (Word.comp (xcLS1_tW50 d) (xcLS1_tAOut d)).braids := by
  simp only [xcLS1_tHWPiσ, xcLS1_tPair, xcLS1_tY, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-! ### The segments as 1-cells and the segment shapes -/

/-- Word 39's segment: `s2^Z … s7` then the sink `C*_7 = sinkAtF F X`. -/
abbrev xcLS1_tSeg39 (d : TwoDualizableData A) := (xcLS1_tW39 d).eval ≫ sinkAtF d.coevDual (xcLS1_tX d).eval

/-- Word 45's segment: the sink at strands 3–4, then the fired letters `s2 … s7`. -/
abbrev xcLS1_tSeg45 (d : TwoDualizableData A) :=
  (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (xcLS1_tY d).eval)) ≫ (xcLS1_tW45 d).eval

/-- Word 50's segment: `s1^Z (U ⊗ s2) … (U ⊗ s7)` then the sink `sinkAtF F X`. -/
abbrev xcLS1_tSeg50 (d : TwoDualizableData A) := (xcLS1_tW50 d).eval ≫ sinkAtF d.coevDual (xcLS1_tX d).eval

/-- A cell on the segment of word 39 to that of word 45, whiskered under the eleven prefix factors and over the tail `E6 s8 Ca Ed C2`. -/
def xcLS1_tSegOf₃₉ (d : TwoDualizableData A) (M N P : A ⟶ A) (φ : xcLS1_tSeg39 d ≅ xcLS1_tSeg45 d) :
    g1eBCarry39Word39 d M N P ≅ g1eBCarry39Word45 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
      ((xcLS1_tReg₆ _ _ _ _ _ _ _ ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso φ _ ≪≫ (xcLS1_tReg₇ _ _ _ _ _ _ _ _).symm)))))))))))

/-- A cell on the segment of word 45 to that of word 50, whiskered under the eleven prefix factors and over the tail. -/
def xcLS1_tSegOf₄₅ (d : TwoDualizableData A) (M N P : A ⟶ A) (φ : xcLS1_tSeg45 d ≅ xcLS1_tSeg50 d) :
    g1eBCarry39Word45 d M N P ≅ gamma1S4Word50 d M N P :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
    (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _
      (xcLS1_tReg₇ _ _ _ _ _ _ _ _ ≪≫ whiskerRightIso φ _ ≪≫ (xcLS1_tReg₇ _ _ _ _ _ _ _ _ ≪≫ (α_ _ _ _).symm).symm)))))))))))

/-! ### The sink's form: `sinkAtF` against `Obj.hom` and the unit removal -/

/-- `(F ⊗ e) ⊙ ((U_I ⊗ e) ⊙ L_R) ≅ (F ⊗ U_R) ⊙ L_R` for an identity-like `e` (the unit constraint of `⊗`). -/
def xcLS1_tSinkBr {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R : B} (e : R ⟶ R) (ι : e ≅ 𝟙 R) :
    (F ⊗ₘ e) ≫ ((𝟙 (unitObj B) ⊗ₘ e) ≫ lunit R) ≅ (F ⊗ₘ 𝟙 R) ≫ lunit R :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl F) ι)) _ ≪≫
    whiskerLeftIso _ (whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 (unitObj B))) ι) ≪≫
      (tensorFun B).mapId (unitObj B, R)) _ ≪≫ λ_ _)

/-- The sink at the tail of the segment: `t.hom F ⊙ ε_t ≅ (F ⊗ U_X) ⊙ L_X` (the sink letter without its associator). -/
def xcLS1_tSinkT (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_HWZ d).tgt ≫ Obj.eraseHom (xcLS1_HWZ d).tgt ≅
      (d.coevDual ⊗ₘ 𝟙 (xcLS1_tX d).eval) ≫ lunit (xcLS1_tX d).eval :=
  xcLS1_tSinkBr d.coevDual (Obj.hom d.coevDual (xcLS1_tXh d)) (Obj.homIdIso (unitObj B) (xcLS1_tXh d))

/-- The sink at the head of the segment: `s.hom F ⊙ ε_s ≅ U_A ⊗ (U_A* ⊗ ((F ⊗ U_Y) ⊙ L_Y))`. -/
def xcLS1_tSinkS (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_HWZ d).src ≫ Obj.eraseHom (xcLS1_HWZ d).src ≅
      𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((d.coevDual ⊗ₘ 𝟙 (xcLS1_tY d).eval) ≫ lunit (xcLS1_tY d).eval)) :=
  tensorLeftComp A _ _ ≪≫ tlIso A (tensorLeftComp d.dual _ _ ≪≫
    tlIso d.dual (xcLS1_tSinkBr d.coevDual (Obj.hom d.coevDual (xcLS1_tYh d)) (Obj.homIdIso (unitObj B) (xcLS1_tYh d))))

/-- The associator of word 45's sink letter merged back into it: `AIn ⊙ (U ⊗ (U ⊗ ((F ⊗ U) ⊙ L))) ≅ U ⊗ (U ⊗ sinkAtF F Y)`. -/
def xcLS1_tAInMerge (d : TwoDualizableData A) :
    (xcLS1_tAIn d).eval ≫ (𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((d.coevDual ⊗ₘ 𝟙 (xcLS1_tY d).eval) ≫ lunit (xcLS1_tY d).eval))) ≅
      𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ sinkAtF d.coevDual (xcLS1_tY d).eval) :=
  tensorLeftComp A _ _ ≪≫ tlIso A (tensorLeftComp d.dual _ _)

/-! ### The cells -/

/-- **The transport cell** of moves 40–45, `SEG39 ≅ SEG45`: the sink's letter regrouped, G4's bracketing to the hole-word's (`rebr`), the
sink's form (`xcLS1_tSinkT`), the transport of `xcLS1_HWZ` along `d.coevDual` read backwards, the unit removal (`Word.eraseNat`) read
backwards, the sink's form at the head (`xcLS1_tSinkS`), the erased station to G4's fired letters (`rebr`), the associator merged into the
sink letter (`xcLS1_tAInMerge`). -/
def xcLS1_tCell (d : TwoDualizableData A) : xcLS1_tSeg39 d ≅ xcLS1_tSeg45 d :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (rebr (Word.comp (xcLS1_tW39 d) (xcLS1_tAOut d)) (Word.comp (xcLS1_tAIn d) (xcLS1_tHWZσ d)) (xcLS1_tBr39 d)) _ ≪≫
    whiskerLeftIso _ (xcLS1_tSinkT d).symm ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (Word.transport d.coevDual (xcLS1_HWZ d)).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (Word.eraseNat (xcLS1_HWZ d) (xcLS1_feHWZp d) (xcLS1_feHWZh d)).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (xcLS1_tSinkS d) _ ≪≫ whiskerLeftIso _ (rebr (xcLS1_feHWZe d) (xcLS1_tW45 d) (xcLS1_tBr45 d))) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (xcLS1_tAInMerge d) _

/-- **The unit-side cell** of moves 46–52, `SEG45 ≅ SEG50`: the mirror image of `xcLS1_tCell` on `xcLS1_HWPi` read forwards: G4's fired
letters to the erased station (`rebr`), the sink's form at the head, the unit removal, the transport of `xcLS1_HWPi` along `d.coevDual`,
the sink's form at the tail, the hole-word's bracketing to G4's (`rebr`), the sink's letter regrouped. -/
def xcLS1_uCell (d : TwoDualizableData A) : xcLS1_tSeg45 d ≅ xcLS1_tSeg50 d :=
  whiskerRightIso (xcLS1_tAInMerge d).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (rebr (xcLS1_tW45 d) (xcLS1_feHWPie d) (xcLS1_tBr45' d)) ≪≫
      whiskerRightIso (xcLS1_tSinkS d).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (Word.eraseNat (xcLS1_HWPi d) (xcLS1_feHWPip d) (xcLS1_feHWPih d)) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (Word.transport d.coevDual (xcLS1_HWPi d)) _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerLeftIso _ (xcLS1_tSinkT d) ≪≫
    whiskerRightIso (rebr (Word.comp (xcLS1_tAIn d) (xcLS1_tHWPiσ d)) (Word.comp (xcLS1_tW50 d) (xcLS1_tAOut d)) (xcLS1_tBr50 d)) _ ≪≫
    α_ _ _ _

end

end TwoDualizableData

end Cattrace

