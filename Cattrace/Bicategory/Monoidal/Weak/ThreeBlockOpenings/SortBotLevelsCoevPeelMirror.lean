import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPextMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsConvMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCells
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BoxMoveGenericCellsFlatMirror
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockOpenings.SortBotLevelsCoevPeel

/-!
# MIRROR — The front pieces and the letter brick B2 of the core identity (G1, step (E))

DAG node `lem_three_block_openings_sort_bot_upper_levels_coev` (G2 hand su): the mirror, under the design's dictionary (CANONICAL_FORMS.md v3.4, md5 aab8048c, §5), of lv's
`SortBotLevelsCoevPeel` (f496bbdb), generated from the frozen/landed text by `gen/gen_file.py` (statements, Iso bodies and proofs by the token mirror; the front pieces and the letter brick B2° of the core identity).
The Lean text is authoritative; the paragraph below is lv's module doc read through the NAME dictionary only (tensor
factors inside the prose are not reversed). Prepared in su's sandbox (lean/.sandbox/G2/sort_upper) to land right behind the lower module.

DAG node `lem_three_block_openings_sort_bot_levels_coev` (G2 hand lv). `pextMirror Φ C` (`SortBotLevelsCoevPext`) at a prefix extended by the
letters of the `S`-closing word (B1) or by `a` (B2), in terms of `pextMirror` at the shorter prefix: on one side the two front pieces `L•_Y ⊗ U` and
`(C ⊗ U_Y) ⊗ U` pass the letters one at a time (`k9MirrorGen`, `k10MirrorGen`, `k11MirrorGen`, resp. `k12MirrorGen`, as `nestedCoevLHSMirror` does), on the other the letters
are read in the slot `U_{A⊗A'} ⊗ (−)` at the carried block (`Conv`'s `slotToCarriedGenMirror`, resp. `prefixRegroupNoFMirror`). `frontStep` converts the
passed front `((L•_Y ⊗ U_K) ⊗ U_W) ⊙ (((C ⊗ U_Y) ⊗ U_K) ⊗ U_W)` into the form `pextMirror` expects at the block `Y ⊗ K` (Stay's `λ` for `L•`,
`runitInvTensor`, and `a` past `C ⊗ U`, `k16Gen`, under `− ⊗ U_W`). Both statements are generic (block `C`, strand `W`, prefix `Φ` free).
B1 (`pext_closing`) is stated in `SortBotLevelsCoevClosing` (it needs the unit loop of G3's `UnitLoopWeak` for the letter `R_Y`); B2 is here,
TO BE PROVED.
Source: Campbell–Ponto, proof of Proposition 6.11.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B]

section Front

variable {A A' Y K W : B} (C : unitObj B ⟶ A' ⊗ A)

/-- Mirror of `frontStep` (`SortBotLevelsCoevPeel`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The passed front `((L•_Y ⊗ U_K) ⊗ U_W) ⊙ (((C ⊗ U_Y) ⊗ U_K) ⊗ U_W)` in `pextMirror`'s form at the block `Y ⊗ K`:
`L•_Y ⊗ U_K = L•_{Y⊗K} ⊙ a_{I,Y,K}` (`runitInvTensor`) and `a_{I,Y,K} ⊙ ((C ⊗ U_Y) ⊗ U_K) = (C ⊗ U_{Y⊗K}) ⊙ a_{A⊗A',Y,K}` (`k16Gen`), under
`− ⊗ U_W`. -/
def frontStepMirror :
    (𝟙 W ⊗ₘ (𝟙 K ⊗ₘ runitInv Y)) ≫ (𝟙 W ⊗ₘ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))) ≅
      (𝟙 W ⊗ₘ runitInv (K ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A)) :=
  whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (runitInvTensor K Y)) ≪≫ (tensorLeftComp W (runitInv (K ⊗ Y)) (assoc K Y (unitObj B))).symm) (𝟙 W ⊗ₘ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ runitInv (K ⊗ Y)) (tensorLeftComp W (assoc K Y (unitObj B)) (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C)) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (k16Gen K Y C)) ≪≫ (tensorLeftComp W (𝟙 (K ⊗ Y) ⊗ₘ C) (assoc K Y (A' ⊗ A))).symm)

/-- Mirror of `pextF₁` (`SortBotLevelsCoevPeel`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pextMirror` at a prefix whose front carries one extra factor `K`: the passed front converted (`frontStepMirror`), then `pextMirror`. -/
def pextF₁Mirror (Φ : unitObj B ⟶ W ⊗ (K ⊗ Y)) :
    Φ ≫ (𝟙 W ⊗ₘ (𝟙 K ⊗ₘ runitInv Y)) ≫ (𝟙 W ⊗ₘ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C))) ≅
      runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ C) ≫ (Φ ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W (K ⊗ Y) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A)) :=
  whiskerLeftIso Φ (frontStepMirror C) ≪⊗≫
    whiskerRightIso (pextMirror Φ C) (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A)) ≪⊗≫
    Iso.refl _

/-- Mirror of `pextF₁_natural` (`SortBotLevelsCoevPeel`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pextF₁Mirror` is natural in its prefix (`pextMirror_natural` and `whisker_exchange` with `frontStepMirror`). -/
theorem pextF₁Mirror_natural {Φ Φ' : unitObj B ⟶ W ⊗ (K ⊗ Y)} (θ : Φ ⟶ Φ') :
    θ ▷ ((𝟙 W ⊗ₘ (𝟙 K ⊗ₘ runitInv Y)) ≫ (𝟙 W ⊗ₘ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≫ (pextF₁Mirror C Φ').hom =
      (pextF₁Mirror C Φ).hom ≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ C) ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (A' ⊗ A))) ▷ (assoc W (K ⊗ Y) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A))))) := by
  simp only [pextF₁Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.assoc]
  calc _ = 𝟙 _ ⊗≫
        (θ ▷ ((𝟙 W ⊗ₘ (𝟙 K ⊗ₘ runitInv Y)) ≫ (𝟙 W ⊗ₘ (𝟙 K ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≫ Φ' ◁ (frontStepMirror C).hom) ⊗≫
        (pextMirror Φ' C).hom ▷ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A)) ⊗≫
        𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫
          (Φ ◁ (frontStepMirror C).hom ≫ θ ▷ ((𝟙 W ⊗ₘ runitInv (K ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A)))) ⊗≫
          (pextMirror Φ' C).hom ▷ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A)) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫
          Φ ◁ (frontStepMirror C).hom ⊗≫
          (θ ▷ ((𝟙 W ⊗ₘ runitInv (K ⊗ Y)) ≫ (𝟙 W ⊗ₘ (𝟙 (K ⊗ Y) ⊗ₘ C))) ≫ (pextMirror Φ' C).hom) ▷ (𝟙 W ⊗ₘ assoc K Y (A' ⊗ A)) ⊗≫
          𝟙 _ := by
        bicategory
    _ = _ := by
        rw [pextMirror_natural]
        bicategory

end Front

section Front₂

variable {A A' Y A₁ A₂ W : B} (C : unitObj B ⟶ A' ⊗ A) (Φ₁ : unitObj B ⟶ W ⊗ (A₂ ⊗ (A₁ ⊗ Y)))

/-- Mirror of `frontConv₂` (`SortBotLevelsCoevPeel`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). The front passed twice (`K := A₁`, then `A₂`) in `pextMirror`'s form at the block `(Y ⊗ A₁) ⊗ A₂`: `frontStepMirror` at `(Y, A₁)` under `(− ⊗ U_{A₂}) ⊗ U_W`
(split and merged by `tensorLeftComp`), then `frontStepMirror` at `(Y ⊗ A₁, A₂)`. -/
def frontConv₂Mirror :
    (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≅
      (𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) :=
  tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y)) (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))) ≪≫ (tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W)) (frontStepMirror C (K := A₁) (W := A₂))) ≪≫ (tensorLeftComp W (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y)) ((𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) ≫ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))).symm ≪≫ whiskerLeftIso (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ runitInv (A₁ ⊗ Y))) (tensorLeftComp W (𝟙 A₂ ⊗ₘ (𝟙 (A₁ ⊗ Y) ⊗ₘ C)) (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (frontStepMirror C (K := A₂) (W := W)) (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)

/-- Mirror of `pextF₂` (`SortBotLevelsCoevPeel`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pextMirror` at a prefix whose front carries two extra factors `A₁`, `A₂`: `frontConv₂Mirror`, then `pextMirror`. -/
def pextF₂Mirror :
    Φ₁ ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C)))) ≅
      runitInv (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ C) ≫ (Φ₁ ⊗ₘ 𝟙 (A' ⊗ A)) ≫ assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))) :=
  whiskerLeftIso Φ₁ (frontConv₂Mirror C) ≪⊗≫
    whiskerRightIso (pextMirror Φ₁ C) ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ≪⊗≫
    Iso.refl _

/-- Mirror of `pextF₂_natural` (`SortBotLevelsCoevPeel`), generated from the landed text by su's `gen/gen_parts.py`: the Lean text is the token-level mirror
and is authoritative; the prose is the lower docstring read through the NAME dictionary only (tensor factors inside the prose are not reversed). `pextF₂Mirror` is natural in its prefix. -/
theorem pextF₂Mirror_natural {Φ Φ' : unitObj B ⟶ W ⊗ (A₂ ⊗ (A₁ ⊗ Y))} (θ : Φ ⟶ Φ') :
    θ ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))))) ≫ (pextF₂Mirror C Φ').hom =
      (pextF₂Mirror C Φ).hom ≫ runitInv (unitObj B) ◁ ((𝟙 (unitObj B) ⊗ₘ C) ◁ ((tensorFun B).map₂ (θ ×ₘ 𝟙 (𝟙 (A' ⊗ A))) ▷ (assoc W (A₂ ⊗ (A₁ ⊗ Y)) (A' ⊗ A) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))))) := by
  simp only [pextF₂Mirror, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.comp_id, Category.assoc]
  calc _ = 𝟙 _ ⊗≫
        (θ ▷ ((𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ runitInv Y))) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ (𝟙 A₁ ⊗ₘ (𝟙 Y ⊗ₘ C))))) ≫ Φ' ◁ (frontConv₂Mirror C).hom) ⊗≫
        (pextMirror Φ' C).hom ▷ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫
        𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫
          (Φ ◁ (frontConv₂Mirror C).hom ≫ θ ▷ ((𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C)) ≫ (𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A))))) ⊗≫
          (pextMirror Φ' C).hom ▷ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫
          Φ ◁ (frontConv₂Mirror C).hom ⊗≫
          (θ ▷ ((𝟙 W ⊗ₘ runitInv (A₂ ⊗ (A₁ ⊗ Y))) ≫ (𝟙 W ⊗ₘ (𝟙 (A₂ ⊗ (A₁ ⊗ Y)) ⊗ₘ C))) ≫ (pextMirror Φ' C).hom) ▷ ((𝟙 W ⊗ₘ assoc A₂ (A₁ ⊗ Y) (A' ⊗ A)) ≫ (𝟙 W ⊗ₘ (𝟙 A₂ ⊗ₘ assoc A₁ Y (A' ⊗ A)))) ⊗≫
          𝟙 _ := by
        bicategory
    _ = _ := by
        rw [pextMirror_natural]
        bicategory

end Front₂

end Cattrace.MonoidalBicategory
