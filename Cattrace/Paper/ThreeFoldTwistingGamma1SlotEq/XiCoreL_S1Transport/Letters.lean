import Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Tools

/-! # `XiCoreL_S1Transport.Letters`: the stations of the carried segment and the braid equalities of its six letters

G3 worker a450e, 2026-10-27 09:20Z; module `Cattrace.Paper.ThreeFoldTwistingGamma1SlotEq.XiCoreL_S1Transport.Letters`; no `sorry`; prefix `xcLS1_t`.
The shared data of the six per-letter statements `xcLS1_tLet1 … xcLS1_tLet6` (modules `XiCoreL_S1Transport.Letter1_stmt … Letter6_stmt`) of the
transport (T) `xcLS1_transport`: letter `k` carries the sink from station `k` (hole at depth `nₖ`; depths 2, 3, 1, 2, 2, 0, 0 at stations 0 … 6) to
station `k-1`, along the hole-word letter `xcLS1_tLk` (Tools) of the station `xcLS1_HWZ = (((((L1 ⬝ L2) ⬝ L3) ⬝ L4) ⬝ L5) ⬝ L6)`.

At station `k`: `xcLS1_tRhk`/`xcLS1_tRk` = the strands after the pair (over `Option B` / over `B`); `xcLS1_tAInkw` = the pair-grouping associator
`a•_{A,A*,Rₖ}` under the station's prefix strands (G4's right-nested bracketing to the hole-word's); `xcLS1_tSk = U_{P₁} ⊗ (… ⊗ ((F ⊗ U_Rₖ) ⊙ L_Rₖ))`
= the sink without its associator; `xcLS1_tσk : Hₖ.hom F ⊙ ε_{Hₖ} ≅ Sₖ` = the sink form (`xcLS1_tSinkBr` under the prefix, Tools' `xcLS1_tSinkD*`);
`xcLS1_tMk : AInₖ ⊙ Sₖ ≅ Cₖ` = the merge into G4's sink `Cₖ = U ⊗ (… ⊗ sinkAtF F Rₖ)` (`tensorLeftComp`; at depth 0, stations 5 and 6,
`Cₖ = AInₖ ⊙ Sₖ` definitionally and there is no merge). For letter `k`: `xcLS1_tLkσ = ((xcLS1_tLk).subst pair).fill I` = the hole-word letter on the
ten strands (its eval is `(Lk.fill (A ⊗ A*)).eval` definitionally), `xcLS1_tLk_proper`/`_holes`, and the braid equalities `xcLS1_tLetk_br`
(`Gₖ ⬝ AInₖ` vs `AInₖ₋₁ ⬝ Lkσ`, G4's letter of word 39 then the pair grouped, against the pair grouped then the hole-word letter) and
`xcLS1_tLetk_brE` (the erased hole-word letter against G4's fired letter `Fₖ` of word 45), both by `simp`. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace TwoDualizableData

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {A : B}

set_option linter.unusedSimpArgs false   -- the braid proofs share one `simp` set

noncomputable section

/-! ### The stations: the strands after the pair, the pair-grouping associators, the sink forms, the merges -/

/-- Station 0: the strands after the pair (hole at depth 2, under `A d.dual`). -/
abbrev xcLS1_tRh0 (d : TwoDualizableData A) : Obj (Option B) :=
  ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))

/-- Station 0: the strands after the pair, on `B`. -/
abbrev xcLS1_tR0 (d : TwoDualizableData A) : Obj B :=
  ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))

/-- Station 0: the pair-grouping associator `a•_{A,A*,R0}` under the prefix (G4's bracketing to the hole-word's). -/
abbrev xcLS1_tAIn0w (d : TwoDualizableData A) :=
  Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_tR0 d)))

/-- Station 0: the sink without its associator, `U ⊗ (… ⊗ ((F ⊗ U_R) ⊙ L_R))`. -/
abbrev xcLS1_tS0 (d : TwoDualizableData A) := 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((d.coevDual ⊗ₘ 𝟙 (xcLS1_tR0 d).eval) ≫ lunit (xcLS1_tR0 d).eval))

/-- Station 0: the sink form, `H.hom F ⊙ ε_H ≅ S`. -/
def xcLS1_tσ0 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL1 d).src ≫ Obj.eraseHom (xcLS1_tL1 d).src ≅ xcLS1_tS0 d :=
  xcLS1_tSinkD2 A d.dual d.coevDual (Obj.hom d.coevDual (xcLS1_tRh0 d)) (Obj.homIdIso (unitObj B) (xcLS1_tRh0 d))

/-- Station 0: the associator merged into G4's sink, `AIn ⊙ S ≅ U ⊗ (… ⊗ sinkAtF F R)`. -/
def xcLS1_tM0 (d : TwoDualizableData A) : (xcLS1_tAIn0w d).eval ≫ xcLS1_tS0 d ≅ 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (sinkAtF d.coevDual (xcLS1_tR0 d).eval)) :=
  tensorLeftComp A _ _ ≪≫ tlIso A (tensorLeftComp d.dual _ _)

/-- Station 1: the strands after the pair (hole at depth 3, under `A d.dual A`). -/
abbrev xcLS1_tRh1 (d : TwoDualizableData A) : Obj (Option B) :=
  ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))

/-- Station 1: the strands after the pair, on `B`. -/
abbrev xcLS1_tR1 (d : TwoDualizableData A) : Obj B :=
  ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))

/-- Station 1: the pair-grouping associator `a•_{A,A*,R1}` under the prefix (G4's bracketing to the hole-word's). -/
abbrev xcLS1_tAIn1w (d : TwoDualizableData A) :=
  Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_tR1 d))))

/-- Station 1: the sink without its associator, `U ⊗ (… ⊗ ((F ⊗ U_R) ⊙ L_R))`. -/
abbrev xcLS1_tS1 (d : TwoDualizableData A) := 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ ((d.coevDual ⊗ₘ 𝟙 (xcLS1_tR1 d).eval) ≫ lunit (xcLS1_tR1 d).eval)))

/-- Station 1: the sink form, `H.hom F ⊙ ε_H ≅ S`. -/
def xcLS1_tσ1 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL2 d).src ≫ Obj.eraseHom (xcLS1_tL2 d).src ≅ xcLS1_tS1 d :=
  xcLS1_tSinkD3 A d.dual A d.coevDual (Obj.hom d.coevDual (xcLS1_tRh1 d)) (Obj.homIdIso (unitObj B) (xcLS1_tRh1 d))

/-- Station 1: the associator merged into G4's sink, `AIn ⊙ S ≅ U ⊗ (… ⊗ sinkAtF F R)`. -/
def xcLS1_tM1 (d : TwoDualizableData A) : (xcLS1_tAIn1w d).eval ≫ xcLS1_tS1 d ≅ 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (𝟙 A ⊗ₘ (sinkAtF d.coevDual (xcLS1_tR1 d).eval))) :=
  tensorLeftComp A _ _ ≪≫ tlIso A (tensorLeftComp d.dual _ _ ≪≫ tlIso d.dual (tensorLeftComp A _ _))

/-- Station 2: the strands after the pair (hole at depth 1, under `A`). -/
abbrev xcLS1_tRh2 (d : TwoDualizableData A) : Obj (Option B) :=
  ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A))))))))

/-- Station 2: the strands after the pair, on `B`. -/
abbrev xcLS1_tR2 (d : TwoDualizableData A) : Obj B :=
  ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A)))))))

/-- Station 2: the pair-grouping associator `a•_{A,A*,R2}` under the prefix (G4's bracketing to the hole-word's). -/
abbrev xcLS1_tAIn2w (d : TwoDualizableData A) :=
  Word.whiskerL (Obj.atom A) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_tR2 d))

/-- Station 2: the sink without its associator, `U ⊗ (… ⊗ ((F ⊗ U_R) ⊙ L_R))`. -/
abbrev xcLS1_tS2 (d : TwoDualizableData A) := 𝟙 A ⊗ₘ ((d.coevDual ⊗ₘ 𝟙 (xcLS1_tR2 d).eval) ≫ lunit (xcLS1_tR2 d).eval)

/-- Station 2: the sink form, `H.hom F ⊙ ε_H ≅ S`. -/
def xcLS1_tσ2 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL3 d).src ≫ Obj.eraseHom (xcLS1_tL3 d).src ≅ xcLS1_tS2 d :=
  xcLS1_tSinkD1 A d.coevDual (Obj.hom d.coevDual (xcLS1_tRh2 d)) (Obj.homIdIso (unitObj B) (xcLS1_tRh2 d))

/-- Station 2: the associator merged into G4's sink, `AIn ⊙ S ≅ U ⊗ (… ⊗ sinkAtF F R)`. -/
def xcLS1_tM2 (d : TwoDualizableData A) : (xcLS1_tAIn2w d).eval ≫ xcLS1_tS2 d ≅ 𝟙 A ⊗ₘ (sinkAtF d.coevDual (xcLS1_tR2 d).eval) :=
  tensorLeftComp A _ _

/-- Station 3: the strands after the pair (hole at depth 2, under `A d.dual`). -/
abbrev xcLS1_tRh3 (d : TwoDualizableData A) : Obj (Option B) :=
  ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor (Obj.atom (some A)))))))

/-- Station 3: the strands after the pair, on `B`. -/
abbrev xcLS1_tR3 (d : TwoDualizableData A) : Obj B :=
  ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor (Obj.atom A))))))

/-- Station 3: the pair-grouping associator `a•_{A,A*,R3}` under the prefix (G4's bracketing to the hole-word's). -/
abbrev xcLS1_tAIn3w (d : TwoDualizableData A) :=
  Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_tR3 d)))

/-- Station 3: the sink without its associator, `U ⊗ (… ⊗ ((F ⊗ U_R) ⊙ L_R))`. -/
abbrev xcLS1_tS3 (d : TwoDualizableData A) := 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((d.coevDual ⊗ₘ 𝟙 (xcLS1_tR3 d).eval) ≫ lunit (xcLS1_tR3 d).eval))

/-- Station 3: the sink form, `H.hom F ⊙ ε_H ≅ S`. -/
def xcLS1_tσ3 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL4 d).src ≫ Obj.eraseHom (xcLS1_tL4 d).src ≅ xcLS1_tS3 d :=
  xcLS1_tSinkD2 A d.dual d.coevDual (Obj.hom d.coevDual (xcLS1_tRh3 d)) (Obj.homIdIso (unitObj B) (xcLS1_tRh3 d))

/-- Station 3: the associator merged into G4's sink, `AIn ⊙ S ≅ U ⊗ (… ⊗ sinkAtF F R)`. -/
def xcLS1_tM3 (d : TwoDualizableData A) : (xcLS1_tAIn3w d).eval ≫ xcLS1_tS3 d ≅ 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (sinkAtF d.coevDual (xcLS1_tR3 d).eval)) :=
  tensorLeftComp A _ _ ≪≫ tlIso A (tensorLeftComp d.dual _ _)

/-- Station 4: the strands after the pair (hole at depth 2, under `A d.dual`). -/
abbrev xcLS1_tRh4 (d : TwoDualizableData A) : Obj (Option B) :=
  ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))

/-- Station 4: the strands after the pair, on `B`. -/
abbrev xcLS1_tR4 (d : TwoDualizableData A) : Obj B :=
  ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))

/-- Station 4: the pair-grouping associator `a•_{A,A*,R4}` under the prefix (G4's bracketing to the hole-word's). -/
abbrev xcLS1_tAIn4w (d : TwoDualizableData A) :=
  Word.whiskerL (Obj.atom A) (Word.whiskerL (Obj.atom d.dual) (Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_tR4 d)))

/-- Station 4: the sink without its associator, `U ⊗ (… ⊗ ((F ⊗ U_R) ⊙ L_R))`. -/
abbrev xcLS1_tS4 (d : TwoDualizableData A) := 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ ((d.coevDual ⊗ₘ 𝟙 (xcLS1_tR4 d).eval) ≫ lunit (xcLS1_tR4 d).eval))

/-- Station 4: the sink form, `H.hom F ⊙ ε_H ≅ S`. -/
def xcLS1_tσ4 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL5 d).src ≫ Obj.eraseHom (xcLS1_tL5 d).src ≅ xcLS1_tS4 d :=
  xcLS1_tSinkD2 A d.dual d.coevDual (Obj.hom d.coevDual (xcLS1_tRh4 d)) (Obj.homIdIso (unitObj B) (xcLS1_tRh4 d))

/-- Station 4: the associator merged into G4's sink, `AIn ⊙ S ≅ U ⊗ (… ⊗ sinkAtF F R)`. -/
def xcLS1_tM4 (d : TwoDualizableData A) : (xcLS1_tAIn4w d).eval ≫ xcLS1_tS4 d ≅ 𝟙 A ⊗ₘ (𝟙 d.dual ⊗ₘ (sinkAtF d.coevDual (xcLS1_tR4 d).eval)) :=
  tensorLeftComp A _ _ ≪≫ tlIso A (tensorLeftComp d.dual _ _)

/-- Station 5: the strands after the pair (hole at depth 0, under `∅`). -/
abbrev xcLS1_tRh5 (d : TwoDualizableData A) : Obj (Option B) :=
  ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))

/-- Station 5: the strands after the pair, on `B`. -/
abbrev xcLS1_tR5 (d : TwoDualizableData A) : Obj B :=
  ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))))

/-- Station 5: the pair-grouping associator `a•_{A,A*,R5}` under the prefix (G4's bracketing to the hole-word's). -/
abbrev xcLS1_tAIn5w (d : TwoDualizableData A) :=
  Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_tR5 d)

/-- Station 5: the sink without its associator, `U ⊗ (… ⊗ ((F ⊗ U_R) ⊙ L_R))`. -/
abbrev xcLS1_tS5 (d : TwoDualizableData A) := (d.coevDual ⊗ₘ 𝟙 (xcLS1_tR5 d).eval) ≫ lunit (xcLS1_tR5 d).eval

/-- Station 5: the sink form, `H.hom F ⊙ ε_H ≅ S`. -/
def xcLS1_tσ5 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL6 d).src ≫ Obj.eraseHom (xcLS1_tL6 d).src ≅ xcLS1_tS5 d :=
  xcLS1_tSinkBr d.coevDual (Obj.hom d.coevDual (xcLS1_tRh5 d)) (Obj.homIdIso (unitObj B) (xcLS1_tRh5 d))

/-- Station 6: the strands after the pair (hole at depth 0, under `∅`). -/
abbrev xcLS1_tRh6 (d : TwoDualizableData A) : Obj (Option B) :=
  ((Obj.atom (some A)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor ((Obj.atom (some d.dual)).tensor ((Obj.atom (some A)).tensor (Obj.atom (some d.dual)))))))))

/-- Station 6: the strands after the pair, on `B`. -/
abbrev xcLS1_tR6 (d : TwoDualizableData A) : Obj B :=
  ((Obj.atom A).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor ((Obj.atom d.dual).tensor ((Obj.atom A).tensor (Obj.atom d.dual))))))))

/-- Station 6: the pair-grouping associator `a•_{A,A*,R6}` under the prefix (G4's bracketing to the hole-word's). -/
abbrev xcLS1_tAIn6w (d : TwoDualizableData A) :=
  Word.assocInv (Obj.atom A) (Obj.atom d.dual) (xcLS1_tR6 d)

/-- Station 6: the sink without its associator, `U ⊗ (… ⊗ ((F ⊗ U_R) ⊙ L_R))`. -/
abbrev xcLS1_tS6 (d : TwoDualizableData A) := (d.coevDual ⊗ₘ 𝟙 (xcLS1_tR6 d).eval) ≫ lunit (xcLS1_tR6 d).eval

/-- Station 6: the sink form, `H.hom F ⊙ ε_H ≅ S`. -/
def xcLS1_tσ6 (d : TwoDualizableData A) :
    Obj.hom d.coevDual (xcLS1_tL6 d).tgt ≫ Obj.eraseHom (xcLS1_tL6 d).tgt ≅ xcLS1_tS6 d :=
  xcLS1_tSinkBr d.coevDual (Obj.hom d.coevDual (xcLS1_tRh6 d)) (Obj.homIdIso (unitObj B) (xcLS1_tRh6 d))

/-! ### The letters on the ten strands, their properness, and the braid equalities -/

/-- Letter 1 (`s2^Z`) with the pair's two strands substituted for the hole (its eval is `(Lk.fill (A ⊗ A*)).eval`). -/
abbrev xcLS1_tL1σ (d : TwoDualizableData A) := ((xcLS1_tL1 d).subst (xcLS1_tPair d)).fill (unitObj B)

theorem xcLS1_tL1_proper (d : TwoDualizableData A) : (xcLS1_tL1 d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_tL1_holes (d : TwoDualizableData A) : (xcLS1_tL1 d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- Letter 1: G4's letter then the pair grouped, and the pair grouped then the hole-word letter, have the same braids. -/
theorem xcLS1_tLet1_br (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tG1 d) (xcLS1_tAIn1w d)).braids = (Word.comp (xcLS1_tAIn0w d) (xcLS1_tL1σ d)).braids := by
  simp only [xcLS1_tL1σ, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
    List.nil_append, List.append_nil]

/-- Letter 1: the erased hole-word letter has the braids of G4's fired letter. -/
theorem xcLS1_tLet1_brE (d : TwoDualizableData A) :
    ((xcLS1_tL1 d).erase (xcLS1_tL1_proper d) (xcLS1_tL1_holes d)).braids = (xcLS1_tF1 d).braids := by
  simp only [Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux,
    Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- Letter 2 (`s3^Z`) with the pair's two strands substituted for the hole (its eval is `(Lk.fill (A ⊗ A*)).eval`). -/
abbrev xcLS1_tL2σ (d : TwoDualizableData A) := ((xcLS1_tL2 d).subst (xcLS1_tPair d)).fill (unitObj B)

theorem xcLS1_tL2_proper (d : TwoDualizableData A) : (xcLS1_tL2 d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_tL2_holes (d : TwoDualizableData A) : (xcLS1_tL2 d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- Letter 2: G4's letter then the pair grouped, and the pair grouped then the hole-word letter, have the same braids. -/
theorem xcLS1_tLet2_br (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tG2 d) (xcLS1_tAIn2w d)).braids = (Word.comp (xcLS1_tAIn1w d) (xcLS1_tL2σ d)).braids := by
  simp only [xcLS1_tL2σ, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
    List.nil_append, List.append_nil]

/-- Letter 2: the erased hole-word letter has the braids of G4's fired letter. -/
theorem xcLS1_tLet2_brE (d : TwoDualizableData A) :
    ((xcLS1_tL2 d).erase (xcLS1_tL2_proper d) (xcLS1_tL2_holes d)).braids = (xcLS1_tF2 d).braids := by
  simp only [Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux,
    Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- Letter 3 (`s4^Z`) with the pair's two strands substituted for the hole (its eval is `(Lk.fill (A ⊗ A*)).eval`). -/
abbrev xcLS1_tL3σ (d : TwoDualizableData A) := ((xcLS1_tL3 d).subst (xcLS1_tPair d)).fill (unitObj B)

theorem xcLS1_tL3_proper (d : TwoDualizableData A) : (xcLS1_tL3 d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_tL3_holes (d : TwoDualizableData A) : (xcLS1_tL3 d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- Letter 3: G4's letter then the pair grouped, and the pair grouped then the hole-word letter, have the same braids. -/
theorem xcLS1_tLet3_br (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tG3 d) (xcLS1_tAIn3w d)).braids = (Word.comp (xcLS1_tAIn2w d) (xcLS1_tL3σ d)).braids := by
  simp only [xcLS1_tL3σ, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
    List.nil_append, List.append_nil]

/-- Letter 3: the erased hole-word letter has the braids of G4's fired letter. -/
theorem xcLS1_tLet3_brE (d : TwoDualizableData A) :
    ((xcLS1_tL3 d).erase (xcLS1_tL3_proper d) (xcLS1_tL3_holes d)).braids = (xcLS1_tF3 d).braids := by
  simp only [Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux,
    Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- Letter 4 (`s5`) with the pair's two strands substituted for the hole (its eval is `(Lk.fill (A ⊗ A*)).eval`). -/
abbrev xcLS1_tL4σ (d : TwoDualizableData A) := ((xcLS1_tL4 d).subst (xcLS1_tPair d)).fill (unitObj B)

theorem xcLS1_tL4_proper (d : TwoDualizableData A) : (xcLS1_tL4 d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_tL4_holes (d : TwoDualizableData A) : (xcLS1_tL4 d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- Letter 4: G4's letter then the pair grouped, and the pair grouped then the hole-word letter, have the same braids. -/
theorem xcLS1_tLet4_br (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tG4 d) (xcLS1_tAIn4w d)).braids = (Word.comp (xcLS1_tAIn3w d) (xcLS1_tL4σ d)).braids := by
  simp only [xcLS1_tL4σ, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
    List.nil_append, List.append_nil]

/-- Letter 4: the erased hole-word letter has the braids of G4's fired letter. -/
theorem xcLS1_tLet4_brE (d : TwoDualizableData A) :
    ((xcLS1_tL4 d).erase (xcLS1_tL4_proper d) (xcLS1_tL4_holes d)).braids = (xcLS1_tF4 d).braids := by
  simp only [Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux,
    Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- Letter 5 (`s6^Z`) with the pair's two strands substituted for the hole (its eval is `(Lk.fill (A ⊗ A*)).eval`). -/
abbrev xcLS1_tL5σ (d : TwoDualizableData A) := ((xcLS1_tL5 d).subst (xcLS1_tPair d)).fill (unitObj B)

theorem xcLS1_tL5_proper (d : TwoDualizableData A) : (xcLS1_tL5 d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_tL5_holes (d : TwoDualizableData A) : (xcLS1_tL5 d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- Letter 5: G4's letter then the pair grouped, and the pair grouped then the hole-word letter, have the same braids. -/
theorem xcLS1_tLet5_br (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tG5 d) (xcLS1_tAIn5w d)).braids = (Word.comp (xcLS1_tAIn4w d) (xcLS1_tL5σ d)).braids := by
  simp only [xcLS1_tL5σ, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
    List.nil_append, List.append_nil]

/-- Letter 5: the erased hole-word letter has the braids of G4's fired letter. -/
theorem xcLS1_tLet5_brE (d : TwoDualizableData A) :
    ((xcLS1_tL5 d).erase (xcLS1_tL5_proper d) (xcLS1_tL5_holes d)).braids = (xcLS1_tF5 d).braids := by
  simp only [Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux,
    Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

/-- Letter 6 (`s7`) with the pair's two strands substituted for the hole (its eval is `(Lk.fill (A ⊗ A*)).eval`). -/
abbrev xcLS1_tL6σ (d : TwoDualizableData A) := ((xcLS1_tL6 d).subst (xcLS1_tPair d)).fill (unitObj B)

theorem xcLS1_tL6_proper (d : TwoDualizableData A) : (xcLS1_tL6 d).Proper := Word.proper_of_properB _ rfl
theorem xcLS1_tL6_holes (d : TwoDualizableData A) : (xcLS1_tL6 d).src.holes ≤ 1 := Obj.holes_le_one _ rfl

/-- Letter 6: G4's letter then the pair grouped, and the pair grouped then the hole-word letter, have the same braids. -/
theorem xcLS1_tLet6_br (d : TwoDualizableData A) :
    (Word.comp (xcLS1_tG6 d) (xcLS1_tAIn6w d)).braids = (Word.comp (xcLS1_tAIn5w d) (xcLS1_tL6σ d)).braids := by
  simp only [xcLS1_tL6σ, xcLS1_tPair, Word.subst, Obj.subst, Word.fill, Obj.fill, Word.braids, Word.braidsAux, Obj.strands, List.append_assoc,
    List.nil_append, List.append_nil]

/-- Letter 6: the erased hole-word letter has the braids of G4's fired letter. -/
theorem xcLS1_tLet6_brE (d : TwoDualizableData A) :
    ((xcLS1_tL6 d).erase (xcLS1_tL6_proper d) (xcLS1_tL6_holes d)).braids = (xcLS1_tF6 d).braids := by
  simp only [Word.erase, Word.glueL, Word.glueR, Word.braidE, Word.assocE, Word.assocInvE, Obj.erase, Obj.glue, Obj.isHole, Word.braids, Word.braidsAux,
    Obj.strands, List.append_assoc, List.nil_append, List.append_nil]

end

end TwoDualizableData

end Cattrace
