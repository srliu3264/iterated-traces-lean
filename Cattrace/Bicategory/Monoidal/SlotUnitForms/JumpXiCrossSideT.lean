import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpXiCrossSuffixT

/-!
# The crossing side of L1''₁(T) in bundle coordinates (XT-2) — a G2 part of the stacked Ξ-stretch core

The second G2 part of the proof of `jumpsUnderSource_eq_srcAcrossT₁` (G3's statement, `SlotUnitForms/JumpXiCore`; the
complete proof file is `lean/.sandbox/G2/G3handoff/xicoreT/JumpXiCoreT_G2.lean`), on `JumpXiCrossSuffixT` (XT-1). Contents:
`tlComp₂₂_nest_eq` (`U_X ⊗ (U_Y ⊗ −)` on a square through the merges of its events), `srcAcrossBlockOneT_h₁_eq` (the brick's
first end letter as a pasting), `natSqT_inv_eq`, `carryT_eq` (the carry algebra of the crossing side: `srcBottomPast_conj` at
`regroupAiT`, `srcBottomPast_comp` three times), `coreT_eq` (the core of the crossing side: XT-1 and one exchange) and
**XT-2 `crossSideT_eq`** (frozen statement of `xicoreT/JumpXiCoreT_stmt.lean` v2, md5 0462c0b67e6eb8f67341e54abe28219c,
verbatim). Section-local notations as in the frozen file (`aZ ↦ aZ₀`, `xa ↦ xa₀`, `M₂ ↦ Mc₂`, `M₃ ↦ Mc₃` renamed in G2's code
only). Author: G2 (2026-10-26).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace
namespace BraidedMonoidalBicategory

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B]

noncomputable section

section XiCoreTAssembly

variable {v : B} (E : unitObj B ⟶ v) (w₁ w₄ : B) (Tw : Obj B) {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂)

local notation "T" => Tw.eval
local notation "zZ" => (z₁ ⊗ z₂)
local notation "GT" => (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ Tw.eval))
local notation "GT'" => (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ (z₁ ⊗ (z₂ ⊗ Tw.eval))))
local notation "G₁" => (𝟙 w₁ ⊗ₘ insOne E w₄)
local notation "sIWT" => (srcIns (w₁ ⊗ (w₄ ⊗ Tw.eval)) S)
local notation "sIW'" => (srcIns (w₁ ⊗ (v ⊗ (w₄ ⊗ Tw.eval))) S)
local notation "cB₃T" => (crossBlock₃T z₁ z₂ w₁ v w₄ Tw.eval)
local notation "jusW" => (jumpUnderStrand (w₁ ⊗ w₄) Tw.eval S)
local notation "sABOT" => (srcAcrossBlockOneT E w₁ w₄ Tw.eval)

local notation "Z'" => (z₁ ⊗ (z₂ ⊗ Tw.eval))
local notation "aT" => (assoc w₁ w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "aT'" => (assoc w₁ (v ⊗ w₄) (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "aiT" => (assocInv w₁ w₄ Tw.eval)
local notation "aiT'" => (assocInv w₁ (v ⊗ w₄) Tw.eval)
local notation "aiV" => (assocInv v w₄ Tw.eval)
local notation "aV'" => (assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "g₄" => (insOne E w₄)
local notation "GZ'" => ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "GTT" => ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 Tw.eval)
local notation "sIWb" => (srcIns ((w₁ ⊗ w₄) ⊗ Tw.eval) S)
local notation "sIWb'" => (srcIns ((w₁ ⊗ (v ⊗ w₄)) ⊗ Tw.eval) S)
local notation "sIWm" => (srcIns (w₁ ⊗ ((v ⊗ w₄) ⊗ Tw.eval)) S)
local notation "cUb" => (crossUnder z₁ z₂ (w₁ ⊗ w₄) Tw.eval)
local notation "cUb'" => (crossUnder z₁ z₂ (w₁ ⊗ (v ⊗ w₄)) Tw.eval)
local notation "cB₂T'" => (crossBlock₂T z₁ z₂ w₁ (v ⊗ w₄) Tw.eval)

local notation "aZ₀" => (assoc z₁ z₂ Tw.eval)
local notation "aTZ" => (assoc w₁ w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval))
local notation "aTZ'" => (assoc w₁ (v ⊗ w₄) ((z₁ ⊗ z₂) ⊗ Tw.eval))
local notation "aVZ" => (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval))
local notation "gZ" => (insOne E w₄ ⊗ₘ 𝟙 ((z₁ ⊗ z₂) ⊗ Tw.eval))
local notation "gZ'" => (insOne E w₄ ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "L₄" => (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval))
local notation "xa₀" => (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval)
local notation "GZT" => ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 ((z₁ ⊗ z₂) ⊗ Tw.eval))
local notation "GTT'" => ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ (𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval))
local notation "Wa" => (𝟙 (w₁ ⊗ w₄) ⊗ₘ assoc z₁ z₂ Tw.eval)
local notation "sKW" => (slotKappa w₁ w₄ (assoc z₁ z₂ Tw.eval))
local notation "sKW'" => (slotKappa w₁ (v ⊗ w₄) (assoc z₁ z₂ Tw.eval))
local notation "sKV" => (slotKappa v w₄ (assoc z₁ z₂ Tw.eval))
local notation "A₁" => (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 ((z₁ ⊗ z₂) ⊗ Tw.eval)))
local notation "A₁'" => (assocNat (𝟙 w₁) (insOne E w₄) (𝟙 (z₁ ⊗ (z₂ ⊗ Tw.eval))))
local notation "iR'" => (insOneRegroup E w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))
local notation "bI₄" => (blockInterchange (insOne E w₄) (assoc z₁ z₂ Tw.eval))
local notation "bIG" => (blockInterchange (𝟙 w₁ ⊗ₘ insOne E w₄) (assoc z₁ z₂ Tw.eval))
local notation "tIR" => (tensorIdRight (𝟙 w₁ ⊗ₘ insOne E w₄) (z₁ ⊗ z₂) Tw.eval)
local notation "N₁" => (whiskerNatLeft (𝟙 w₁) (blockInterchange (insOne E w₄) (assoc z₁ z₂ Tw.eval)))
local notation "N₂" => (whiskerNatLeft (𝟙 w₁) (slotKappa v w₄ (assoc z₁ z₂ Tw.eval)))
local notation "tLC₁" => (tensorLeftComp w₁ (insOne E w₄ ⊗ₘ 𝟙 (z₁ ⊗ (z₂ ⊗ Tw.eval))) (assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval))))
local notation "tLC₂" => (tensorLeftComp w₁ (insOne E w₄ ⊗ₘ 𝟙 ((z₁ ⊗ z₂) ⊗ Tw.eval)) (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval)))
local notation "tLC₃" => (tensorLeftComp w₁ (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval)) (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval)))


/-! ### The lemmas of XT-2: the core of the crossing side, and its carry algebra -/

local notation "WsT" => (𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S)
local notation "aiZ3" => (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv w₁ w₄ Tw.eval))
local notation "GT3" => (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ Tw.eval))))
local notation "GTT3" => (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 Tw.eval)))
local notation "sV" => ((𝟙 w₁ ⊗ₘ assocInv v w₄ Tw.eval) ≫ assocInv w₁ (v ⊗ w₄) Tw.eval)
local notation "sV3" =>
  (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ ((𝟙 w₁ ⊗ₘ assocInv v w₄ Tw.eval) ≫ assocInv w₁ (v ⊗ w₄) Tw.eval)))
local notation "TT" => (tlComp₂₂ z₁ (tlComp₂₂ z₂ (regroupAiT E w₁ w₄ Tw)))
local notation "sKI" => (slotKappaInv z₁ z₂ ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 Tw.eval))
local notation "Nsq" => (compNat (slotKappaInv z₁ z₂ ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 Tw.eval))
  (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ insOne E w₄) (𝟙 Tw.eval))
    (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ insOne E w₄)) (𝟙 Tw.eval))
      (compNat (assocNat (𝟙 w₁ ⊗ₘ insOne E w₄) (𝟙 (z₁ ⊗ z₂)) (𝟙 Tw.eval))
        (whiskerNatLeft (𝟙 w₁ ⊗ₘ insOne E w₄) (slotKappa z₁ z₂ (𝟙 Tw.eval)))))))
local notation "Θh" => (compNat (compNat (compNat (srcAcrossBlockOneT_h₁ E w₁ w₄ Tw.eval)
    (assocInvNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ insOne E w₄) (𝟙 Tw.eval)))
  (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ insOne E w₄)) (𝟙 Tw.eval)))
  (assocNat (𝟙 w₁ ⊗ₘ insOne E w₄) (𝟙 (z₁ ⊗ z₂)) (𝟙 Tw.eval)))
local notation "M₁" =>
  (tlComp₂₁ z₁ (tensorLeftComp z₂ (𝟙 w₁ ⊗ₘ assocInv v w₄ Tw.eval) (assocInv w₁ (v ⊗ w₄) Tw.eval)))
local notation "Mc₂" => (tlComp₂₁ z₁ (tensorLeftComp z₂ (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ Tw.eval))
  ((𝟙 w₁ ⊗ₘ assocInv v w₄ Tw.eval) ≫ assocInv w₁ (v ⊗ w₄) Tw.eval)))
local notation "Mc₃" =>
  (tlComp₂₁ z₁ (tensorLeftComp z₂ (assocInv w₁ w₄ Tw.eval) ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 Tw.eval)))
local notation "Wr" => (tlWhisk z₁ (tlWhisk z₂ (regroupAiT E w₁ w₄ Tw)))
local notation "cAi" => (srcBottomPast S (assocInv w₁ w₄ Tw.eval))
local notation "cGT" => (srcBottomPast S (𝟙 w₁ ⊗ₘ insOne E (w₄ ⊗ Tw.eval)))
local notation "cGTT" => (srcBottomPast S ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 Tw.eval))
local notation "cAi'" => (srcBottomPast S (assocInv w₁ (v ⊗ w₄) Tw.eval))
local notation "cV" => (srcBottomPast S (𝟙 w₁ ⊗ₘ assocInv v w₄ Tw.eval))
local notation "Pb" => ((𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ assocInv w₁ w₄ Tw.eval)) ≫ (assocInv z₁ z₂ ((w₁ ⊗ w₄) ⊗ Tw.eval) ≫
  (assocInv (z₁ ⊗ z₂) (w₁ ⊗ w₄) Tw.eval ≫ ((braid (z₁ ⊗ z₂) (w₁ ⊗ w₄) ⊗ₘ 𝟙 Tw.eval) ≫
    assoc (w₁ ⊗ w₄) (z₁ ⊗ z₂) Tw.eval))))
local notation "Pm" => (assocInv z₁ z₂ ((w₁ ⊗ (v ⊗ w₄)) ⊗ Tw.eval) ≫
  (assocInv (z₁ ⊗ z₂) (w₁ ⊗ (v ⊗ w₄)) Tw.eval ≫ ((braid (z₁ ⊗ z₂) (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ 𝟙 Tw.eval) ≫
    assoc (w₁ ⊗ (v ⊗ w₄)) (z₁ ⊗ z₂) Tw.eval)))
local notation "Wa'" => (𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ assoc z₁ z₂ Tw.eval)
local notation "TLC" => (tlComp₂₂ w₁ (slotKappa v w₄ (assoc z₁ z₂ Tw.eval)) ≪≫
  tensorLeftComp w₁ (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval)) (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval)))
local notation "Θt" => (Iso.hom (slotKappa w₁ (v ⊗ w₄) (assoc z₁ z₂ Tw.eval)) ▷
    (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval))) ⊗≫
  assoc w₁ (v ⊗ w₄) ((z₁ ⊗ z₂) ⊗ Tw.eval) ◁ (Iso.hom (tlComp₂₂ w₁ (slotKappa v w₄ (assoc z₁ z₂ Tw.eval))) ≫
    Iso.hom (tensorLeftComp w₁ (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval)) (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval)))))
local notation "Qt" => (crossUnder z₁ z₂ (w₁ ⊗ (v ⊗ w₄)) Tw.eval ≫
  (assoc w₁ (v ⊗ w₄) (z₁ ⊗ (z₂ ⊗ Tw.eval)) ≫ (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))))
local notation "hΘ" => (((𝟙 (w₁ ⊗ (v ⊗ w₄)) ⊗ₘ assoc z₁ z₂ Tw.eval) ≫ assoc w₁ (v ⊗ w₄) (z₁ ⊗ (z₂ ⊗ Tw.eval))) ≫
  (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval))))
local notation "iΘ" => (assoc w₁ (v ⊗ w₄) ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
  (𝟙 w₁ ⊗ₘ (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫ (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval)))))
local notation "iΘ'" => ((assoc w₁ (v ⊗ w₄) ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
  (𝟙 w₁ ⊗ₘ (𝟙 (v ⊗ w₄) ⊗ₘ assoc z₁ z₂ Tw.eval))) ≫ (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval))))
local notation "θb" => ((crossUnder z₁ z₂ (w₁ ⊗ w₄) Tw.eval ◁ Iso.hom (idSplit (𝟙 w₁ ⊗ₘ insOne E w₄) z₁ z₂ Tw.eval) ≫
    Iso.inv (compNat (slotKappaInv z₁ z₂ ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ 𝟙 Tw.eval))
      (compNat (assocInvNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ insOne E w₄) (𝟙 Tw.eval))
        (compNat (whiskerNatRight (braidNat (𝟙 (z₁ ⊗ z₂)) (𝟙 w₁ ⊗ₘ insOne E w₄)) (𝟙 Tw.eval))
          (compNat (assocNat (𝟙 w₁ ⊗ₘ insOne E w₄) (𝟙 (z₁ ⊗ z₂)) (𝟙 Tw.eval))
            (whiskerNatLeft (𝟙 w₁ ⊗ₘ insOne E w₄) (slotKappa z₁ z₂ (𝟙 Tw.eval)))))))) ▷
  (assoc w₁ (v ⊗ w₄) (z₁ ⊗ (z₂ ⊗ Tw.eval)) ≫ (𝟙 w₁ ⊗ₘ assoc v w₄ (z₁ ⊗ (z₂ ⊗ Tw.eval)))))

/-- `U_X ⊗ (U_Y ⊗ −)` on a square, through the merges of its two events. -/
theorem tlComp₂₂_nest_eq (X Y : B) {P Q R U : B} {x : P ⟶ Q} {s' : Q ⟶ U} {s : P ⟶ R} {y : R ⟶ U}
    (n : x ≫ s' ≅ s ≫ y) :
    tlComp₂₂ X (tlComp₂₂ Y n) =
      tlComp₂₁ X (tensorLeftComp Y x s') ≪≫ tlWhisk X (tlWhisk Y n) ≪≫
        (tlComp₂₁ X (tensorLeftComp Y s y)).symm := by
  ext
  simp only [tlComp₂₂, tlComp₂₁, tlWhisk_trans, tlWhisk_symm, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Category.assoc]

/-- The first end letter of the stacked brick is the pasting of `U_{z₁} ⊗ (U_{z₂} ⊗ regroupAiT)` with
`κ⁻_{z₁,z₂}` at the event `G₁ ⊗ U_T`. -/
theorem srcAcrossBlockOneT_h₁_eq : srcAcrossBlockOneT_h₁ E w₁ w₄ Tw.eval = compNat (TT) (sKI) := by
  ext
  simp only [srcAcrossBlockOneT_h₁, regroupAiT, compNat, slotKappaInv, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc, whiskerLeft_comp]
  bicategory

/-- `natSqT` inverted, its carry taken out. -/
theorem natSqT_inv_eq :
    (natSqT E w₁ w₄ Tw S).inv =
      (α_ _ _ _).hom ≫ sIWb ◁ (Nsq).inv ≫ (α_ _ _ _).inv ≫ (cGTT).inv ▷ cUb' ≫ (α_ _ _ _).hom := by
  simp only [natSqT, compNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
    Category.assoc]

/-- **The carry algebra of the stacked crossing side**: the carry of `a•_{w₁,w₄,T}`, the end letter
`U_{z₁} ⊗ (U_{z₂} ⊗ regroupAiT)` inverted and the carry of `GT` backwards equal the carry of `G₁ ⊗ U_T`
backwards, `regroupAiT⁻¹`, the carries of `a•_{w₁,v⊗w₄,T}` and `U_{w₁} ⊗ a•_{v,w₄,T}` and the merge of the
two carried events (`srcBottomPast_conj` at `regroupAiT`, `srcBottomPast_comp` three times). -/
theorem carryT_eq :
    (cAi).hom ▷ GTT3 ⊗≫ sIWT ◁ (TT).inv ⊗≫ (cGT).inv ▷ sV3 =
      𝟙 ((aiT ≫ sIWb) ≫ GTT3) ⊗≫ aiT ◁ (cGTT).inv ⊗≫ (regroupAiT E w₁ w₄ Tw).inv ▷ sIWb' ⊗≫
        GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ (cAi').hom) ⊗≫ GT ◁ ((cV).hom ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aiT'))) ⊗≫
        GT ◁ (sIW' ◁ (M₁).hom) ⊗≫ 𝟙 ((GT ≫ sIW') ≫ sV3) := by
  have H : (squarePaste (cAi) (cGTT)).hom ≫ sIWT ◁ (Mc₃).hom ≫ sIWT ◁ (Wr).inv ≫ sIWT ◁ (Mc₂).inv =
      (regroupAiT E w₁ w₄ Tw).inv ▷ sIWb' ≫
        (squarePaste (cGT) (squarePaste (cV) (cAi') ≪≫ whiskerLeftIso sIW' (M₁))).hom := by
    have E1 := srcBottomPast_conj S (regroupAiT E w₁ w₄ Tw)
    simp only [srcBottomPast_comp] at E1
    have H₀ := congrArg Iso.hom E1
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc] at H₀
    rw [← cancel_epi ((regroupAiT E w₁ w₄ Tw).hom ▷ sIWb'), ← cancel_mono (sIWT ◁ (Mc₂).hom)]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, whiskerLeft_inv_hom, Category.comp_id]
    exact H₀.symm
  rw [tlComp₂₂_nest_eq]
  calc _ = 𝟙 ((aiT ≫ sIWb) ≫ GTT3) ⊗≫
        (aiT ◁ (cGTT).inv ≫ (α_ _ _ _).inv ≫
          ((squarePaste (cAi) (cGTT)).hom ≫ sIWT ◁ (Mc₃).hom ≫ sIWT ◁ (Wr).inv ≫ sIWT ◁ (Mc₂).inv) ≫
          (α_ _ _ _).inv ≫ (cGT).inv ▷ sV3) ⊗≫ 𝟙 ((GT ≫ sIW') ≫ sV3) := by
        simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
          whiskerRightIso_hom, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, whiskerLeft_comp]
        bicategory
    _ = _ := by
        rw [H]
        simp only [squarePaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, hom_inv_whiskerRight, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp, whiskerLeft_comp]
        bicategory

/-- **The core of the stacked crossing side**: the bundle crossing rebracketed (`bundleRebr`, i.e. `κ_{w₁,w₄}`) and the
brick `srcAcrossBlockOneT` equal the event regrouped (`regroupT`), the identity split, the square `Nsq` of the bundle
crossing inverted, the end letter `U_{z₁} ⊗ (U_{z₂} ⊗ regroupAiT)` inverted and the suffix (κ_{w₁,v⊗w₄}, the nesting
of `v, w₄`): XT-1 on the suffix, then the tail letters exchanged with the event's journey backwards. -/
theorem coreT_eq :
    (bundleRebr z₁ z₂ w₁ w₄ Tw).hom ▷ GT' ≫ (sABOT).hom =
      𝟙 ((aiZ3 ≫ (cUb ≫ aT)) ≫ GT') ⊗≫ (aiZ3 ≫ cUb) ◁ regroupT E w₁ w₄ Tw ⊗≫
        (aiZ3 ◁ (cUb ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom ≫ (Nsq).inv)) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
        (TT).inv ▷ (cUb' ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        (GT3 ≫ sV3) ◁ (Pm ◁ Θt) ⊗≫ 𝟙 (GT3 ≫ cB₃T) := by
  calc _ = 𝟙 ((aiZ3 ≫ (cUb ≫ aT)) ≫ GT') ⊗≫
        Pb ◁ ((sKW).hom ▷ GT' ≫ (srcAcrossBlockOneT_h₇ E w₁ w₄ Tw.eval).inv) ⊗≫
        (Θh).inv ▷ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄))) ⊗≫ 𝟙 (GT3 ≫ cB₃T) := by
        rw [bundleRebr_eq_cells]
        simp only [srcAcrossBlockOneT, srcAcrossCore, compNat, bicategoricalIsoComp,
          BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
          BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
          BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso, BicategoricalCoherence.left'_iso,
          BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso,
          BicategoricalCoherence.tensorRight'_iso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
          Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_inv, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = 𝟙 ((aiZ3 ≫ (cUb ≫ aT)) ≫ GT') ⊗≫
        Pb ◁ (𝟙 (((𝟙 (w₁ ⊗ w₄) ⊗ₘ assoc z₁ z₂ Tw.eval) ≫ aT) ≫ GT') ⊗≫
          (𝟙 (w₁ ⊗ w₄) ⊗ₘ assoc z₁ z₂ Tw.eval) ◁ regroupT E w₁ w₄ Tw ⊗≫
          (((𝟙 (w₁ ⊗ w₄) ⊗ₘ assoc z₁ z₂ Tw.eval) ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom ≫
              (whiskerNatLeft (𝟙 w₁ ⊗ₘ insOne E w₄) (slotKappa z₁ z₂ (𝟙 Tw.eval))).inv) ▷
            (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ (𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval)) ◁
            ((slotKappa w₁ (v ⊗ w₄) (assoc z₁ z₂ Tw.eval)).hom ▷ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          ((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ (𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval)) ◁
            (assoc w₁ (v ⊗ w₄) ((z₁ ⊗ z₂) ⊗ Tw.eval) ◁
              (tlComp₂₂ w₁ (slotKappa v w₄ (assoc z₁ z₂ Tw.eval)) ≪≫
                tensorLeftComp w₁ (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval))
                  (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval))).hom) ⊗≫
          𝟙 (((𝟙 w₁ ⊗ₘ insOne E w₄) ⊗ₘ (𝟙 (z₁ ⊗ z₂) ⊗ₘ 𝟙 Tw.eval)) ≫
            (assoc w₁ (v ⊗ w₄) ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫
              (𝟙 w₁ ⊗ₘ (assoc v w₄ ((z₁ ⊗ z₂) ⊗ Tw.eval) ≫ (𝟙 v ⊗ₘ (𝟙 w₄ ⊗ₘ assoc z₁ z₂ Tw.eval))))))) ⊗≫
        (Θh).inv ▷ (aTZ' ≫ (𝟙 w₁ ⊗ₘ (aVZ ≫ L₄))) ⊗≫ 𝟙 (GT3 ≫ cB₃T) := by
        rw [crossSuffixT_eq]
    _ = 𝟙 ((aiZ3 ≫ (cUb ≫ aT)) ≫ GT') ⊗≫ (aiZ3 ≫ cUb) ◁ regroupT E w₁ w₄ Tw ⊗≫
        Pb ◁ (((Wa ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom ≫
              (whiskerNatLeft (𝟙 w₁ ⊗ₘ insOne E w₄) (slotKappa z₁ z₂ (𝟙 Tw.eval))).inv) ▷
            (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
        (_ ◁ Θt ≫ (Θh).inv ▷ iΘ) ⊗≫ 𝟙 (GT3 ≫ cB₃T) := by
        simp only [Iso.trans_hom]
        bicategory
    _ = 𝟙 ((aiZ3 ≫ (cUb ≫ aT)) ≫ GT') ⊗≫ (aiZ3 ≫ cUb) ◁ regroupT E w₁ w₄ Tw ⊗≫
        Pb ◁ (((Wa ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom ≫
              (whiskerNatLeft (𝟙 w₁ ⊗ₘ insOne E w₄) (slotKappa z₁ z₂ (𝟙 Tw.eval))).inv) ▷
            (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
        ((Θh).inv ▷ hΘ ≫ _ ◁ Θt) ⊗≫ 𝟙 (GT3 ≫ cB₃T) := by
        rw [whisker_exchange]
    _ = _ := by
        rw [srcAcrossBlockOneT_h₁_eq]
        simp only [compNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
          Category.assoc, whiskerLeft_comp, comp_whiskerRight]
        bicategory

set_option maxHeartbeats 1000000 in
/-- **(XT-2) The crossing side of the stacked left side in bundle coordinates** (proof: G2) (G2 keeps this piece): after L1 at
`(w₁,w₄,Tw)` (`xiCoreT₁_lhs_shape`), the bundle jump `jusW ▷ a`, `bundleBook₂`, the brick `srcAcrossBlockOneT` and the
carry `srcBottomPast S GT` (inverted) equal: the event `GT'` regrouped through `a_{w₁,w₄,Z'}` into strand form
(`regroupT`), the bundle jump with the event in strand form, the naturality square of the bundle crossing (`natSqT`,
inverted, after the identity split), the event regrouped back through `a•_{w₁,w₄,T}` (`regroupAiT⁻¹`), `bundleBook₂` at
`(w₁, v ⊗ w₄)`, the carry of `U_{w₁} ⊗ a•_{v,w₄,T}` (`srcBottomPast`) and the rebracketing `block₂₃T` to the three-strand
stacked block. Both sides go from `(a• ⊙ ((U_W ⊗ ins_T S) ⊙ a_{w₁,w₄,Z'})) ⊙ GT'` to `GT ⊙ (ins ⊙ crossBlock₃T)`.
**Route.** Cut at the jump `jusW` (an atom on both sides): exchange `jusW ▷ (a ⊙ GT')` with `(sIns ⊙ cU) ◁ regroupT`
(`whisker_exchange`); what remains is the brick identity: (i) the suffix (XT-1) `crossSuffixT_eq`; (ii) the core letters
`assocInvNat U_Z G₁ U_T`, `braidNat U_Z G₁ ⊗ U_T`, `assocNat G₁ U_Z U_T` and `slotKappaInv z₁ z₂ (G₁ ⊗ U_T)` are the same
atoms on both sides (the brick is `srcAcrossCore`'s `compNat`, inverted); (iii) the prefix is the carry algebra: the
brick's `tlComp₂₂ z₁ (tlComp₂₂ z₂ regroupAiT)` after the insertion against `regroupAiT` before it, with the carries
`srcBottomPast S a•_{w₁,w₄,T}` (from `bundleBook₂`), `srcBottomPast S (G₁ ⊗ U_T)` (from `natSqT`),
`srcBottomPast S GT`, `srcBottomPast S a•_{w₁,v⊗w₄,T}` (from `bundleBook₂'`) and `srcBottomPast S (U_{w₁} ⊗ a•_{v,w₄,T})`:
`srcBottomPast_conj S regroupAiT`, `srcBottomPast_comp` (twice, `squarePaste`), `srcBottomPast_split`; the merge cell
`tlComp₂₁ z₁ (tensorLeftComp z₂ (U_{w₁} ⊗ a•_{v,w₄,T}) a•_{w₁,v⊗w₄,T})` is `block₂₃T`'s prefix; the tensorator forms
`tlWhisk z₁ (tlWhisk z₂ −)` against `tlComp₂₂ z₁ (tlComp₂₂ z₂ −)` by `tlComp₂₂_eq_whiskerNatLeft`/`tensorLeftComp`
cancellations. Then `bicategory` between the moves, in a staged `calc` with the hom chains written in `⊗≫` form (the
method of `xiCore₁_assembly`). Tested: letter scan of both sides, 2026-10-26 15:10Z (`hX` 20 letters, `hY` 31 letters,
agreeing up to κA, κB, κC and the carry algebra). -/
theorem crossSideT_eq :
    (aiT ◁ ((jusW).hom ▷ aT)) ▷ GT' ⊗≫
      (bundleBook₂ w₁ w₄ Tw S).hom ▷ GT' ⊗≫ sIWT ◁ (sABOT).hom ⊗≫
      (srcBottomPast S GT).inv ▷ cB₃T ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) =
    𝟙 ((aiT ≫ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ≫ aT)) ≫ GT') ⊗≫
      aiT ◁ ((𝟙 (w₁ ⊗ w₄) ⊗ₘ srcIns Tw.eval S) ◁ regroupT E w₁ w₄ Tw) ⊗≫
      aiT ◁ (((jusW).hom ▷ GZ') ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
      aiT ◁ ((((sIWb ≫ cUb) ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom ≫ (natSqT E w₁ w₄ Tw S).inv) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
      (regroupAiT E w₁ w₄ Tw).inv ▷ ((sIWb' ≫ cUb') ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
      GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((bundleBook₂ w₁ (v ⊗ w₄) Tw S).hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
      GT ◁ ((srcBottomPast S (𝟙 w₁ ⊗ₘ aiV)).hom ▷ (cB₂T' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
      GT ◁ (sIW' ◁ (block₂₃T z₁ z₂ w₁ v w₄ Tw).hom) ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
  calc _ = (aiT ◁ ((jusW).hom ▷ aT)) ▷ GT' ⊗≫ ((cAi).hom ▷ (cUb ≫ aT)) ▷ GT' ⊗≫
        sIWT ◁ ((bundleRebr z₁ z₂ w₁ w₄ Tw).hom ▷ GT' ≫ (sABOT).hom) ⊗≫
        (cGT).inv ▷ cB₃T ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        simp only [bundleBook₂, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
          BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
          BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso,
          BicategoricalCoherence.tensorRight'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory
    _ = (aiT ◁ ((jusW).hom ▷ aT)) ▷ GT' ⊗≫ ((cAi).hom ▷ (cUb ≫ aT)) ▷ GT' ⊗≫
        sIWT ◁ (𝟙 ((aiZ3 ≫ (cUb ≫ aT)) ≫ GT') ⊗≫ (aiZ3 ≫ cUb) ◁ regroupT E w₁ w₄ Tw ⊗≫
          (aiZ3 ◁ (cUb ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom ≫ (Nsq).inv)) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')) ⊗≫
          (TT).inv ▷ (cUb' ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
          (GT3 ≫ sV3) ◁ (Pm ◁ Θt) ⊗≫ 𝟙 (GT3 ≫ cB₃T)) ⊗≫
        (cGT).inv ▷ cB₃T ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        rw [coreT_eq]
    -- the regroup of the event to the front, past the jump and the carry of `a•`
    _ = 𝟙 ((aiT ≫ (WsT ≫ aT)) ≫ GT') ⊗≫
        ((aiT ◁ (jusW).hom ≫ (α_ _ _ _).inv ≫ (cAi).hom ▷ cUb ≫ (α_ _ _ _).hom) ▷ (aT ≫ GT') ≫
          (sIWT ≫ (aiZ3 ≫ cUb)) ◁ regroupT E w₁ w₄ Tw) ⊗≫
        sIWT ◁ ((aiZ3 ◁ (cUb ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom ≫ (Nsq).inv)) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        sIWT ◁ ((TT).inv ▷ (cUb' ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
        sIWT ◁ ((GT3 ≫ sV3) ◁ (Pm ◁ Θt)) ⊗≫
        (cGT).inv ▷ cB₃T ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        bicategory
    _ = 𝟙 ((aiT ≫ (WsT ≫ aT)) ≫ GT') ⊗≫
        ((aiT ≫ WsT) ◁ regroupT E w₁ w₄ Tw ≫
          (aiT ◁ (jusW).hom ≫ (α_ _ _ _).inv ≫ (cAi).hom ▷ cUb ≫ (α_ _ _ _).hom) ▷
            ((GZ' ≫ aT') ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        sIWT ◁ ((aiZ3 ◁ (cUb ◁ (idSplit G₁ z₁ z₂ Tw.eval).hom ≫ (Nsq).inv)) ▷ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        sIWT ◁ ((TT).inv ▷ (cUb' ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
        sIWT ◁ ((GT3 ≫ sV3) ◁ (Pm ◁ Θt)) ⊗≫
        (cGT).inv ▷ cB₃T ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        rw [← whisker_exchange]
    -- the carry of `a•` past the identity split and the square of the bundle crossing
    _ = 𝟙 ((aiT ≫ (WsT ≫ aT)) ≫ GT') ⊗≫ (aiT ≫ WsT) ◁ regroupT E w₁ w₄ Tw ⊗≫
        aiT ◁ ((jusW).hom ▷ ((GZ' ≫ aT') ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        ((cAi).hom ▷ ((cUb ≫ GZ') ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ≫ (sIWT ≫ aiZ3) ◁ θb) ⊗≫
        sIWT ◁ ((TT).inv ▷ (cUb' ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
        sIWT ◁ ((GT3 ≫ sV3) ◁ (Pm ◁ Θt)) ⊗≫
        (cGT).inv ▷ cB₃T ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        bicategory
    _ = 𝟙 ((aiT ≫ (WsT ≫ aT)) ≫ GT') ⊗≫ (aiT ≫ WsT) ◁ regroupT E w₁ w₄ Tw ⊗≫
        aiT ◁ ((jusW).hom ▷ ((GZ' ≫ aT') ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        ((aiT ≫ sIWb) ◁ θb ≫ (cAi).hom ▷ ((GTT3 ≫ cUb') ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
        sIWT ◁ ((TT).inv ▷ (cUb' ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
        sIWT ◁ ((GT3 ≫ sV3) ◁ (Pm ◁ Θt)) ⊗≫
        (cGT).inv ▷ cB₃T ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        rw [← whisker_exchange]
    -- the tail letters past the carry of `GT`
    _ = 𝟙 ((aiT ≫ (WsT ≫ aT)) ≫ GT') ⊗≫ (aiT ≫ WsT) ◁ regroupT E w₁ w₄ Tw ⊗≫
        aiT ◁ ((jusW).hom ▷ ((GZ' ≫ aT') ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (aiT ≫ sIWb) ◁ θb ⊗≫
        (cAi).hom ▷ ((GTT3 ≫ cUb') ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        sIWT ◁ ((TT).inv ▷ (cUb' ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
        ((sIWT ≫ GT3) ◁ (sV3 ◁ (Pm ◁ Θt)) ≫ (cGT).inv ▷ (sV3 ≫ (Pm ≫ iΘ))) ⊗≫
        𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        bicategory
    _ = 𝟙 ((aiT ≫ (WsT ≫ aT)) ≫ GT') ⊗≫ (aiT ≫ WsT) ◁ regroupT E w₁ w₄ Tw ⊗≫
        aiT ◁ ((jusW).hom ▷ ((GZ' ≫ aT') ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (aiT ≫ sIWb) ◁ θb ⊗≫
        (cAi).hom ▷ ((GTT3 ≫ cUb') ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫
        sIWT ◁ ((TT).inv ▷ (cUb' ≫ (aT' ≫ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
        ((cGT).inv ▷ (sV3 ≫ (Pm ≫ hΘ)) ≫ (GT ≫ sIW') ◁ (sV3 ◁ (Pm ◁ Θt))) ⊗≫
        𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        rw [whisker_exchange]
    -- the carry algebra
    _ = 𝟙 ((aiT ≫ (WsT ≫ aT)) ≫ GT') ⊗≫ (aiT ≫ WsT) ◁ regroupT E w₁ w₄ Tw ⊗≫
        aiT ◁ ((jusW).hom ▷ ((GZ' ≫ aT') ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (aiT ≫ sIWb) ◁ θb ⊗≫
        ((cAi).hom ▷ GTT3 ⊗≫ sIWT ◁ (TT).inv ⊗≫ (cGT).inv ▷ sV3) ▷ Qt ⊗≫
        (GT ≫ sIW') ◁ (sV3 ◁ (Pm ◁ Θt)) ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        bicategory
    _ = 𝟙 ((aiT ≫ (WsT ≫ aT)) ≫ GT') ⊗≫ (aiT ≫ WsT) ◁ regroupT E w₁ w₄ Tw ⊗≫
        aiT ◁ ((jusW).hom ▷ ((GZ' ≫ aT') ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (aiT ≫ sIWb) ◁ θb ⊗≫
        (𝟙 ((aiT ≫ sIWb) ≫ GTT3) ⊗≫ aiT ◁ (cGTT).inv ⊗≫ (regroupAiT E w₁ w₄ Tw).inv ▷ sIWb' ⊗≫
          GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ (cAi').hom) ⊗≫ GT ◁ ((cV).hom ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aiT'))) ⊗≫
          GT ◁ (sIW' ◁ (M₁).hom) ⊗≫ 𝟙 ((GT ≫ sIW') ≫ sV3)) ▷ Qt ⊗≫
        (GT ≫ sIW') ◁ (sV3 ◁ (Pm ◁ Θt)) ⊗≫ 𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        rw [carryT_eq]
    -- `κ_{w₁,v⊗w₄}` back before the carry of `U_{w₁} ⊗ a•_{v,w₄,T}` and the merge
    _ = 𝟙 ((aiT ≫ (WsT ≫ aT)) ≫ GT') ⊗≫ (aiT ≫ WsT) ◁ regroupT E w₁ w₄ Tw ⊗≫
        aiT ◁ ((jusW).hom ▷ ((GZ' ≫ aT') ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (aiT ≫ sIWb) ◁ θb ⊗≫
        aiT ◁ ((cGTT).inv ▷ Qt) ⊗≫ (regroupAiT E w₁ w₄ Tw).inv ▷ (sIWb' ≫ Qt) ⊗≫
        GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((cAi').hom ▷ Qt)) ⊗≫
        ((GT ◁ ((cV).hom ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aiT'))) ⊗≫ GT ◁ (sIW' ◁ (M₁).hom)) ▷ (Pm ≫ hΘ) ≫
          (GT ≫ (sIW' ≫ sV3)) ◁ (Pm ◁ ((sKW').hom ▷ (𝟙 w₁ ⊗ₘ aV')))) ⊗≫
        (GT ≫ (sIW' ≫ sV3)) ◁ (Pm ◁ (aTZ' ◁ ((tlComp₂₂ w₁ sKV).hom ≫ (tLC₃).hom))) ⊗≫
        𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        bicategory
    _ = 𝟙 ((aiT ≫ (WsT ≫ aT)) ≫ GT') ⊗≫ (aiT ≫ WsT) ◁ regroupT E w₁ w₄ Tw ⊗≫
        aiT ◁ ((jusW).hom ▷ ((GZ' ≫ aT') ≫ (𝟙 w₁ ⊗ₘ aV'))) ⊗≫ (aiT ≫ sIWb) ◁ θb ⊗≫
        aiT ◁ ((cGTT).inv ▷ Qt) ⊗≫ (regroupAiT E w₁ w₄ Tw).inv ▷ (sIWb' ≫ Qt) ⊗≫
        GT ◁ ((𝟙 w₁ ⊗ₘ aiV) ◁ ((cAi').hom ▷ Qt)) ⊗≫
        ((GT ≫ (((𝟙 w₁ ⊗ₘ aiV) ≫ sIWm) ≫ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aiT')))) ◁ (Pm ◁ ((sKW').hom ▷ (𝟙 w₁ ⊗ₘ aV'))) ≫
          (GT ◁ ((cV).hom ▷ (𝟙 z₁ ⊗ₘ (𝟙 z₂ ⊗ₘ aiT'))) ⊗≫ GT ◁ (sIW' ◁ (M₁).hom)) ▷ (Pm ≫ iΘ')) ⊗≫
        (GT ≫ (sIW' ≫ sV3)) ◁ (Pm ◁ (aTZ' ◁ ((tlComp₂₂ w₁ sKV).hom ≫ (tLC₃).hom))) ⊗≫
        𝟙 (GT ≫ (sIW' ≫ cB₃T)) := by
        rw [← whisker_exchange]
    _ = _ := by
        rw [natSqT_inv_eq]
        simp only [bundleBook₂, block₂₃T, bundleRebr_eq_cells, bicategoricalIsoComp, BicategoricalCoherence.whiskerLeft_iso,
          BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
          BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.right_iso,
          BicategoricalCoherence.left'_iso, BicategoricalCoherence.right'_iso, BicategoricalCoherence.tensorRight_iso,
          BicategoricalCoherence.tensorRight'_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, Category.assoc, Category.id_comp, Category.comp_id, whiskerLeft_comp,
          comp_whiskerRight]
        bicategory


end XiCoreTAssembly

end

end BraidedMonoidalBicategory
end Cattrace
