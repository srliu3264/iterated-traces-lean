import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat

/-!
# The sink-across-crossing brick "above" is natural in its strands

`sinkAcrossCrossAbove` (`NecklaceSinkMoves`) carries a sink on the two strands above the strand `w` of a braided bundle
`(w y₁ y₂ r)` across the crossing `⟦z ▷ (w r)⟧` (the crossing `G2a` of the γ₁ side-B walk at step 15, the sink `C7`).
This file proves that its two instances along letters `g : r ⟶ r₂`, `k : T ⟶ T₂` on its strands satisfy the modification
axiom (`sinkAcrossCrossAbove_isModif_strand`), factor by factor as `SinkCrossNat` does for `sinkAcrossCrossBottom`: the
regrouping under `z`, `w` (`sinkRegroup_isModif_strand`, the tensorators), the transport across the pair crossing
(`pairCrossNatR_squarePaste_comm`, the right-nested reading of `pairCrossNat_squarePaste_comm`, read as an axiom by
`IsModif.of_hex'`), the unit constraint and `sinkUnregroup` under `w`, and the bookkeeping `rebr` of the brick
(`sinkAcrossCrossAboveRebr_cell`, the formal cell: re-associations and one `whiskerLComp`). The `rebr` is identified with
an explicit formal `Cell` by `rebr_eq_cell`, so the results depend on the bookkeeping node's `sorry` theorems
(`threeFoldBraid_quasistrictBookkeeping`, `Cell.eval_unique`) and on nothing else beyond the standard axioms, exactly as the
brick itself does in the γ₁ chain.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

section PairCrossR

/-- The pseudonaturality square of the pair crossing in the right-nested association (the `Word.transport` of the
generated pair-crossing word `(𝟙 Z ⊗ a•) ⊙ (a• ⊙ ((b ⊗ U_T) ⊙ (a ⊙ a)))`, as `sinkAcrossCrossAboveTr` reads it). -/
def pairCrossNatR {Z Z' U U' V V' T T' : B} (z : Z ⟶ Z') (u : U ⟶ U') (v : V ⟶ V') (t : T ⟶ T') :
    (z ⊗ₘ (u ⊗ₘ (v ⊗ₘ t))) ≫
        ((𝟙 Z' ⊗ₘ assocInv U' V' T') ≫ assocInv Z' (U' ⊗ V') T' ≫ (braid Z' (U' ⊗ V') ⊗ₘ 𝟙 T') ≫
          assoc (U' ⊗ V') Z' T' ≫ assoc U' V' (Z' ⊗ T')) ≅
      ((𝟙 Z ⊗ₘ assocInv U V T) ≫ assocInv Z (U ⊗ V) T ≫ (braid Z (U ⊗ V) ⊗ₘ 𝟙 T) ≫ assoc (U ⊗ V) Z T ≫
          assoc U V (Z ⊗ T)) ≫ (u ⊗ₘ (v ⊗ₘ (z ⊗ₘ t))) :=
  compNat (whiskerNatLeft z (assocInvNat u v t)) (compNat (assocInvNat z (u ⊗ₘ v) t)
    (compNat (whiskerNatRight (braidNat z (u ⊗ₘ v)) t) (compNat (assocNat (u ⊗ₘ v) z t) (assocNat u v (z ⊗ₘ t)))))

variable {Z Zf Zg Zfg U Uf Ug Ufg V Vf Vg Vfg T Tf Tg Tfg : B}
  {z₁ : Z ⟶ Zf} {z₂ : Zf ⟶ Zfg} {z₂' : Z ⟶ Zg} {z₁' : Zg ⟶ Zfg}
  {u₁ : U ⟶ Uf} {u₂ : Uf ⟶ Ufg} {u₂' : U ⟶ Ug} {u₁' : Ug ⟶ Ufg}
  {v₁ : V ⟶ Vf} {v₂ : Vf ⟶ Vfg} {v₂' : V ⟶ Vg} {v₁' : Vg ⟶ Vfg}
  {t₁ : T ⟶ Tf} {t₂ : Tf ⟶ Tfg} {t₂' : T ⟶ Tg} {t₁' : Tg ⟶ Tfg}

/-- **Two events cross the right-nested pair crossing in either order** (`pairCrossNat_squarePaste_comm` with the five
letter commutations pasted along the right-nested tree by `squarePaste_hcomp_conj`). -/
theorem pairCrossNatR_squarePaste_comm (θz : z₁ ≫ z₂ ≅ z₂' ≫ z₁') (θu : u₁ ≫ u₂ ≅ u₂' ≫ u₁')
    (θv : v₁ ≫ v₂ ≅ v₂' ≫ v₁') (θt : t₁ ≫ t₂ ≅ t₂' ≫ t₁') :
    whiskerRightIso (nestedInterchangeR θz θu (postNat (tensorFun B)
          (Iso.prod θv θt : (v₁ ×ₘ t₁) ≫ (v₂ ×ₘ t₂) ≅ (v₂' ×ₘ t₂') ≫ (v₁' ×ₘ t₁')))).symm
          ((𝟙 Zfg ⊗ₘ assocInv Ufg Vfg Tfg) ≫ assocInv Zfg (Ufg ⊗ Vfg) Tfg ≫ (braid Zfg (Ufg ⊗ Vfg) ⊗ₘ 𝟙 Tfg) ≫
            assoc (Ufg ⊗ Vfg) Zfg Tfg ≫ assoc Ufg Vfg (Zfg ⊗ Tfg)) ≪≫
        squarePaste (pairCrossNatR z₁ u₁ v₁ t₁) (pairCrossNatR z₂ u₂ v₂ t₂) =
      squarePaste (pairCrossNatR z₂' u₂' v₂' t₂') (pairCrossNatR z₁' u₁' v₁' t₁') ≪≫
        whiskerLeftIso ((𝟙 Z ⊗ₘ assocInv U V T) ≫ assocInv Z (U ⊗ V) T ≫ (braid Z (U ⊗ V) ⊗ₘ 𝟙 T) ≫
            assoc (U ⊗ V) Z T ≫ assoc U V (Z ⊗ T))
          (nestedInterchangeR θu θv (postNat (tensorFun B)
            (Iso.prod θz θt : (z₁ ×ₘ t₁) ≫ (z₂ ×ₘ t₂) ≅ (z₂' ×ₘ t₂') ≫ (z₁' ×ₘ t₁')))).symm :=
  squarePaste_hcomp_conj (whiskerNatLeft z₁ (assocInvNat u₁ v₁ t₁)) (whiskerNatLeft z₁' (assocInvNat u₁' v₁' t₁'))
      (whiskerNatLeft z₂' (assocInvNat u₂' v₂' t₂')) (whiskerNatLeft z₂ (assocInvNat u₂ v₂ t₂))
      (compNat (assocInvNat z₁ (u₁ ⊗ₘ v₁) t₁) (compNat (whiskerNatRight (braidNat z₁ (u₁ ⊗ₘ v₁)) t₁)
        (compNat (assocNat (u₁ ⊗ₘ v₁) z₁ t₁) (assocNat u₁ v₁ (z₁ ⊗ₘ t₁)))))
      (compNat (assocInvNat z₁' (u₁' ⊗ₘ v₁') t₁') (compNat (whiskerNatRight (braidNat z₁' (u₁' ⊗ₘ v₁')) t₁')
        (compNat (assocNat (u₁' ⊗ₘ v₁') z₁' t₁') (assocNat u₁' v₁' (z₁' ⊗ₘ t₁')))))
      (compNat (assocInvNat z₂' (u₂' ⊗ₘ v₂') t₂') (compNat (whiskerNatRight (braidNat z₂' (u₂' ⊗ₘ v₂')) t₂')
        (compNat (assocNat (u₂' ⊗ₘ v₂') z₂' t₂') (assocNat u₂' v₂' (z₂' ⊗ₘ t₂')))))
      (compNat (assocInvNat z₂ (u₂ ⊗ₘ v₂) t₂) (compNat (whiskerNatRight (braidNat z₂ (u₂ ⊗ₘ v₂)) t₂)
        (compNat (assocNat (u₂ ⊗ₘ v₂) z₂ t₂) (assocNat u₂ v₂ (z₂ ⊗ₘ t₂))))) _ _ _
    (pairCross_letter1_squarePaste_comm θz θu θv θt)
    (squarePaste_hcomp_conj (assocInvNat z₁ (u₁ ⊗ₘ v₁) t₁) (assocInvNat z₁' (u₁' ⊗ₘ v₁') t₁')
        (assocInvNat z₂' (u₂' ⊗ₘ v₂') t₂') (assocInvNat z₂ (u₂ ⊗ₘ v₂) t₂)
        (compNat (whiskerNatRight (braidNat z₁ (u₁ ⊗ₘ v₁)) t₁)
          (compNat (assocNat (u₁ ⊗ₘ v₁) z₁ t₁) (assocNat u₁ v₁ (z₁ ⊗ₘ t₁))))
        (compNat (whiskerNatRight (braidNat z₁' (u₁' ⊗ₘ v₁')) t₁')
          (compNat (assocNat (u₁' ⊗ₘ v₁') z₁' t₁') (assocNat u₁' v₁' (z₁' ⊗ₘ t₁'))))
        (compNat (whiskerNatRight (braidNat z₂' (u₂' ⊗ₘ v₂')) t₂')
          (compNat (assocNat (u₂' ⊗ₘ v₂') z₂' t₂') (assocNat u₂' v₂' (z₂' ⊗ₘ t₂'))))
        (compNat (whiskerNatRight (braidNat z₂ (u₂ ⊗ₘ v₂)) t₂)
          (compNat (assocNat (u₂ ⊗ₘ v₂) z₂ t₂) (assocNat u₂ v₂ (z₂ ⊗ₘ t₂)))) _ _ _
      (crossLetter_assocInv θz (postNat (tensorFun B)
        (Iso.prod θu θv : (u₁ ×ₘ v₁) ≫ (u₂ ×ₘ v₂) ≅ (u₂' ×ₘ v₂') ≫ (u₁' ×ₘ v₁'))) θt)
      (squarePaste_hcomp_conj (whiskerNatRight (braidNat z₁ (u₁ ⊗ₘ v₁)) t₁)
          (whiskerNatRight (braidNat z₁' (u₁' ⊗ₘ v₁')) t₁') (whiskerNatRight (braidNat z₂' (u₂' ⊗ₘ v₂')) t₂')
          (whiskerNatRight (braidNat z₂ (u₂ ⊗ₘ v₂)) t₂)
          (compNat (assocNat (u₁ ⊗ₘ v₁) z₁ t₁) (assocNat u₁ v₁ (z₁ ⊗ₘ t₁)))
          (compNat (assocNat (u₁' ⊗ₘ v₁') z₁' t₁') (assocNat u₁' v₁' (z₁' ⊗ₘ t₁')))
          (compNat (assocNat (u₂' ⊗ₘ v₂') z₂' t₂') (assocNat u₂' v₂' (z₂' ⊗ₘ t₂')))
          (compNat (assocNat (u₂ ⊗ₘ v₂) z₂ t₂) (assocNat u₂ v₂ (z₂ ⊗ₘ t₂))) _ _ _
        (crossLetter_braid θz (postNat (tensorFun B)
          (Iso.prod θu θv : (u₁ ×ₘ v₁) ≫ (u₂ ×ₘ v₂) ≅ (u₂' ×ₘ v₂') ≫ (u₁' ×ₘ v₁'))) θt)
        (squarePaste_hcomp_conj (assocNat (u₁ ⊗ₘ v₁) z₁ t₁) (assocNat (u₁' ⊗ₘ v₁') z₁' t₁')
            (assocNat (u₂' ⊗ₘ v₂') z₂' t₂') (assocNat (u₂ ⊗ₘ v₂) z₂ t₂)
            (assocNat u₁ v₁ (z₁ ⊗ₘ t₁)) (assocNat u₁' v₁' (z₁' ⊗ₘ t₁')) (assocNat u₂' v₂' (z₂' ⊗ₘ t₂'))
            (assocNat u₂ v₂ (z₂ ⊗ₘ t₂)) _ _ _
          (crossLetter_assoc θz (postNat (tensorFun B)
            (Iso.prod θu θv : (u₁ ×ₘ v₁) ≫ (u₂ ×ₘ v₂) ≅ (u₂' ×ₘ v₂') ≫ (u₁' ×ₘ v₁'))) θt)
          (crossLetter_assoc θv θu (postNat (tensorFun B)
            (Iso.prod θz θt : (z₁ ×ₘ t₁) ≫ (z₂ ×ₘ t₂) ≅ (z₂' ×ₘ t₂') ≫ (z₁' ×ₘ t₁')))))))

end PairCrossR

/-- The pseudonaturality square of the generated crossing of the strand `z` over the bundle `(w, u, v, r)` with the
nesting letters under `w` (`sinkAcrossCrossAbove`'s long word `⟦z ▷ (w y₁ y₂ r)⟧`, as its bookkeeping writes it). -/
def longCrossNatAbove {Z Z' W W' U U' V V' R R' T T' : B} (z : Z ⟶ Z') (w : W ⟶ W') (u : U ⟶ U') (v : V ⟶ V')
    (g : R ⟶ R') (t : T ⟶ T') :=
  compNat (compNat (compNat
      (whiskerNatLeft z (compNat (whiskerNatLeft w (compNat (whiskerNatLeft u (assocInvNat v g t))
        (assocInvNat u (v ⊗ₘ g) t))) (assocInvNat w (u ⊗ₘ (v ⊗ₘ g)) t)))
      (assocInvNat z (w ⊗ₘ (u ⊗ₘ (v ⊗ₘ g))) t))
      (whiskerNatRight (braidNat z (w ⊗ₘ (u ⊗ₘ (v ⊗ₘ g)))) t))
    (compNat (assocNat (w ⊗ₘ (u ⊗ₘ (v ⊗ₘ g))) z t)
      (compNat (assocNat w (u ⊗ₘ (v ⊗ₘ g)) (z ⊗ₘ t))
        (whiskerNatLeft w (compNat (assocNat u (v ⊗ₘ g) (z ⊗ₘ t)) (whiskerNatLeft u (assocNat v g (z ⊗ₘ t)))))))

end BraidedMonoidalBicategory

namespace MonoidalBicategory

section Rebr

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

open BraidedMonoidalBicategory in
/-- The bookkeeping cell of the brick is the re-association of its letters with the two nesting letters under `z`
merged (`Cell.compAssoc`s and one `Cell.whiskerLComp`), as a formal cell (`rebr_eq_cell`, the blocked node
`lem_3_fold_braid_compat_assoc_bookkeeping`). -/
theorem sinkAcrossCrossAboveRebr_cell (z w y₁ y₂ r T : B) :
    sinkAcrossCrossAboveRebr z w y₁ y₂ r T =
      (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL (Obj.atom z) (Word.whiskerL (Obj.atom w) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T))))) (Word.comp (Word.whiskerL (Obj.atom z) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom T))) (Word.comp (Word.assocInv (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom T)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))))) (Obj.atom T)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom z) (Obj.atom T)) (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.tensor (Obj.atom z) (Obj.atom T))))))) (Word.whiskerL (Obj.atom w) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.tensor (Obj.atom z) (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom r) (Obj.tensor (Obj.atom z) (Obj.atom T))))))))
      (Cell.trans (Cell.compR
          (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL (Obj.atom z) (Word.whiskerL (Obj.atom w) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T))))) (Word.whiskerL (Obj.atom z) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom T))) (Word.comp (Word.assocInv (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom T)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))))) (Obj.atom T)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom z) (Obj.atom T)) (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.tensor (Obj.atom z) (Obj.atom T))))))))
            (Cell.trans (Cell.compR (Cell.whiskerLComp (Obj.atom z) (Word.whiskerL (Obj.atom w) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T)))) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom T))) (Word.comp (Word.assocInv (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom T)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))))) (Obj.atom T)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom z) (Obj.atom T)) (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.tensor (Obj.atom z) (Obj.atom T)))))))
              (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL (Obj.atom z) (Word.comp (Word.whiskerL (Obj.atom w) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T)))) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom T)))) (Word.assocInv (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom T)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))))) (Obj.atom T)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom z) (Obj.atom T)) (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.tensor (Obj.atom z) (Obj.atom T)))))))
                (Cell.symm (Cell.compAssoc (Word.comp (Word.whiskerL (Obj.atom z) (Word.comp (Word.whiskerL (Obj.atom w) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T)))) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom T)))) (Word.assocInv (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom T))) (Word.whiskerR (Word.braid (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))))) (Obj.atom T)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom z) (Obj.atom T)) (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.tensor (Obj.atom z) (Obj.atom T))))))))) (Word.whiskerL (Obj.atom w) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.tensor (Obj.atom z) (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom r) (Obj.tensor (Obj.atom z) (Obj.atom T)))))))
        (Cell.trans (Cell.compAssoc (Word.comp (Word.comp (Word.whiskerL (Obj.atom z) (Word.comp (Word.whiskerL (Obj.atom w) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T)))) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom T)))) (Word.assocInv (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom T))) (Word.whiskerR (Word.braid (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))))) (Obj.atom T))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom z) (Obj.atom T)) (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.tensor (Obj.atom z) (Obj.atom T)))) (Word.whiskerL (Obj.atom w) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.tensor (Obj.atom z) (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom r) (Obj.tensor (Obj.atom z) (Obj.atom T)))))))
          (Cell.compL (Word.comp (Word.comp (Word.whiskerL (Obj.atom z) (Word.comp (Word.whiskerL (Obj.atom w) (Word.comp (Word.whiskerL (Obj.atom y₁) (Word.assocInv (Obj.atom y₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.atom T)))) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.atom T)))) (Word.assocInv (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom T))) (Word.whiskerR (Word.braid (Obj.atom z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))))) (Obj.atom T))) (Cell.compAssoc (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)))) (Obj.atom z) (Obj.atom T)) (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r))) (Obj.tensor (Obj.atom z) (Obj.atom T))) (Word.whiskerL (Obj.atom w) (Word.comp (Word.assoc (Obj.atom y₁) (Obj.tensor (Obj.atom y₂) (Obj.atom r)) (Obj.tensor (Obj.atom z) (Obj.atom T))) (Word.whiskerL (Obj.atom y₁) (Word.assoc (Obj.atom y₂) (Obj.atom r) (Obj.tensor (Obj.atom z) (Obj.atom T))))))))))).eval :=
  rebr_eq_cell _ _

end Rebr

section Brick

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
variable {y₁ y₂ r r₂ T T₂ : B}

/-- The transport of the block sink across `⟦z ▷ (w r)⟧` is the right-nested pair-crossing square at the sink. -/
theorem sinkAcrossCrossAboveTr_pairCrossNatR (z w : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (r T : B) :
    sinkAcrossCrossAboveTr z w F r T = pairCrossNatR (𝟙 z) (𝟙 w) (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) (𝟙 T) := rfl

/-- **The transport of the block sink across `⟦z ▷ (w r)⟧` is natural in the strands** `(r, T)`: along `g : r ⟶ r₂`,
`k : T ⟶ T₂`, the two instances of `sinkAcrossCrossAboveTr` satisfy the modification axiom (`pairCrossNatR_squarePaste_comm`
at the events `(U_z, U_w, carry, k)` read as an axiom by `IsModif.of_hex'`). -/
theorem sinkAcrossCrossAboveTr_isModif_strand (z w : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : r ⟶ r₂) (k : T ⟶ T₂) :
    IsModif
      (compNat (whiskerNatLeft (𝟙 z) (whiskerNatLeft (𝟙 w) (whiskerNatRight (sinkBottomPast F g) k)))
        (pairCrossNatR (𝟙 z) (𝟙 w) g k))
      (compNat (pairCrossNatR (𝟙 z) (𝟙 w) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) k)
        (whiskerNatLeft (𝟙 w) (postNat (tensorFun B) (Iso.prod (sinkBottomPast F g) (whiskerNatLeft (𝟙 z) (idNat k))))))
      (sinkAcrossCrossAboveTr z w F r₂ T₂).hom (sinkAcrossCrossAboveTr z w F r T).hom :=
  IsModif.of_hex' (pairCrossNatR_squarePaste_comm (idNat (𝟙 z)) (idNat (𝟙 w)) (sinkBottomPast F g) (idNat k))


/-- **The regrouping associators of the block sink are natural in the strands** (under `z`, `w`): along `g : r ⟶ r₂`,
`k : T ⟶ T₂`, `U_z ⊗ (U_w ⊗ sinkRegroup)` with the two inverse tensorators satisfy the axiom from `U_z ⊗ (U_w ⊗ carry)` to
`(U_z ⊗ (U_w ⊗ nest)) ⊙ (U_z ⊗ (U_w ⊗ (carry ⊗ U_T)))`, whiskered by the pair crossing's square (`tlWhisk_isModif`,
`sinkRegroup_isModif_strand`, `tensorLeftComp_inv_isModif`). -/
theorem sinkAcrossCrossAbove_regroup_isModif_strand (z w : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : r ⟶ r₂) (k : T ⟶ T₂) :
    IsModif (compNat (whiskerNatLeft (𝟙 z) (whiskerNatLeft (𝟙 w) (sinkBottomPast F (g ⊗ₘ k)))) (pairCrossNat (𝟙 z) (𝟙 w) g k))
      (compNat (compNat
          (whiskerNatLeft (𝟙 z) (whiskerNatLeft (𝟙 w)
            (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g k)) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) k))))
          (whiskerNatLeft (𝟙 z) (whiskerNatLeft (𝟙 w) (whiskerNatRight (sinkBottomPast F g) k))))
        (pairCrossNat (𝟙 z) (𝟙 w) g k))
      (whiskerRightIso (tlWhisk z (tlWhisk w (sinkRegroup F r₂ T₂) ≪≫
            (tensorLeftComp w ((𝟙 y₁ ⊗ₘ assocInv y₂ r₂ T₂) ≫ assocInv y₁ (y₂ ⊗ r₂) T₂)
              ((assocInv y₁ y₂ r₂ ≫ (F ⊗ₘ 𝟙 r₂) ≫ lunit r₂) ⊗ₘ 𝟙 T₂)).symm) ≪≫
          (tensorLeftComp z (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r₂ T₂) ≫ assocInv y₁ (y₂ ⊗ r₂) T₂))
            (𝟙 w ⊗ₘ ((assocInv y₁ y₂ r₂ ≫ (F ⊗ₘ 𝟙 r₂) ≫ lunit r₂) ⊗ₘ 𝟙 T₂))).symm) (pairCross z w r₂ T₂)).hom
      (whiskerRightIso (tlWhisk z (tlWhisk w (sinkRegroup F r T) ≪≫
            (tensorLeftComp w ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T)
              ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T)).symm) ≪≫
          (tensorLeftComp z (𝟙 w ⊗ₘ ((𝟙 y₁ ⊗ₘ assocInv y₂ r T) ≫ assocInv y₁ (y₂ ⊗ r) T))
            (𝟙 w ⊗ₘ ((assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) ⊗ₘ 𝟙 T))).symm) (pairCross z w r T)).hom :=
  (IsModif.trans
    (A := tlWhisk z (tlWhisk w (sinkRegroup F r₂ T₂) ≪≫ (tensorLeftComp w _ _).symm))
    (A' := tlWhisk z (tlWhisk w (sinkRegroup F r T) ≪≫ (tensorLeftComp w _ _).symm))
    (B := (tensorLeftComp z _ _).symm) (B' := (tensorLeftComp z _ _).symm)
    (tlWhisk_isModif z (IsModif.trans (A := tlWhisk w (sinkRegroup F r₂ T₂)) (A' := tlWhisk w (sinkRegroup F r T))
      (B := (tensorLeftComp w _ _).symm) (B' := (tensorLeftComp w _ _).symm)
      (tlWhisk_isModif w (sinkRegroup_isModif_strand F g k))
      (tensorLeftComp_inv_isModif w
        (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g k)) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) k))
        (whiskerNatRight (sinkBottomPast F g) k))))
    (tensorLeftComp_inv_isModif z
      (whiskerNatLeft (𝟙 w) (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g k)) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) k)))
      (whiskerNatLeft (𝟙 w) (whiskerNatRight (sinkBottomPast F g) k)))).whiskerRight (pairCrossNat (𝟙 z) (𝟙 w) g k)

/-- **The unit constraint and `sinkUnregroup` under `w` are natural in the strands**: along `g`, `k`, from the pair square
`U_w ⊗ (carry, U_z ⊗ idNat k)` to the un-nesting associators under `w` then the carry past `g ⊗ (U_z ⊗ k)` under `w`
(`tlWhisk_isModif`, `sinkUnregroup_isModif_strand`, `tensorLeftComp_inv_isModif`). -/
theorem sinkAcrossCrossAbove_unregroup_isModif_strand (z w : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : r ⟶ r₂) (k : T ⟶ T₂) :
    IsModif
      (whiskerNatLeft (𝟙 w) (postNat (tensorFun B) (Iso.prod (sinkBottomPast F g) (whiskerNatLeft (𝟙 z) (idNat k)))))
      (compNat
        (whiskerNatLeft (𝟙 w)
          (compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 z ⊗ₘ k)) (whiskerNatLeft (𝟙 y₁) (assocNat (𝟙 y₂) g (𝟙 z ⊗ₘ k)))))
        (whiskerNatLeft (𝟙 w) (sinkBottomPast F (g ⊗ₘ (𝟙 z ⊗ₘ k)))))
      (tlWhisk w (tensorIdRight (assocInv y₁ y₂ r₂ ≫ (F ⊗ₘ 𝟙 r₂) ≫ lunit r₂) z T₂ ≪≫ sinkUnregroup F r₂ (z ⊗ T₂)) ≪≫
        (tensorLeftComp w (assoc y₁ (y₂ ⊗ r₂) (z ⊗ T₂) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r₂ (z ⊗ T₂)))
          (assocInv y₁ y₂ (r₂ ⊗ (z ⊗ T₂)) ≫ (F ⊗ₘ 𝟙 (r₂ ⊗ (z ⊗ T₂))) ≫ lunit (r₂ ⊗ (z ⊗ T₂)))).symm).hom
      (tlWhisk w (tensorIdRight (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) z T ≪≫ sinkUnregroup F r (z ⊗ T)) ≪≫
        (tensorLeftComp w (assoc y₁ (y₂ ⊗ r) (z ⊗ T) ≫ (𝟙 y₁ ⊗ₘ assoc y₂ r (z ⊗ T)))
          (assocInv y₁ y₂ (r ⊗ (z ⊗ T)) ≫ (F ⊗ₘ 𝟙 (r ⊗ (z ⊗ T))) ≫ lunit (r ⊗ (z ⊗ T)))).symm).hom :=
  IsModif.trans
    (A := tlWhisk w (tensorIdRight (assocInv y₁ y₂ r₂ ≫ (F ⊗ₘ 𝟙 r₂) ≫ lunit r₂) z T₂ ≪≫ sinkUnregroup F r₂ (z ⊗ T₂)))
    (A' := tlWhisk w (tensorIdRight (assocInv y₁ y₂ r ≫ (F ⊗ₘ 𝟙 r) ≫ lunit r) z T ≪≫ sinkUnregroup F r (z ⊗ T)))
    (B := (tensorLeftComp w _ _).symm) (B' := (tensorLeftComp w _ _).symm)
    (tlWhisk_isModif w (sinkUnregroup_isModif_strand z F g k))
    (tensorLeftComp_inv_isModif w
      (compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 z ⊗ₘ k)) (whiskerNatLeft (𝟙 y₁) (assocNat (𝟙 y₂) g (𝟙 z ⊗ₘ k))))
      (sinkBottomPast F (g ⊗ₘ (𝟙 z ⊗ₘ k))))

/-- **The bookkeeping of the brick is natural in the strands**: the cell `sinkAcrossCrossAboveRebr` carries the pasting
`(U_z ⊗ (U_w ⊗ nest)) ⊙ (⟦z ▷ (w W)⟧ ⊙ (U_w ⊗ unnest))` of the letter's squares to `longCrossNatAbove` (the formal cell
`sinkAcrossCrossAboveRebr_cell`: the associator axioms and the tensorator `tensorLeftComp_isModif` of the merged
nesting letters under `z`). -/
theorem sinkAcrossCrossAboveRebr_isModif_strand (z w : B) (g : r ⟶ r₂) (k : T ⟶ T₂) :
    IsModif
      (compNat
        (whiskerNatLeft (𝟙 z) (whiskerNatLeft (𝟙 w)
          (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g k)) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) k))))
        (compNat (pairCrossNatR (𝟙 z) (𝟙 w) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) k)
          (whiskerNatLeft (𝟙 w)
            (compNat (assocNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) (𝟙 z ⊗ₘ k)) (whiskerNatLeft (𝟙 y₁) (assocNat (𝟙 y₂) g (𝟙 z ⊗ₘ k)))))))
      (longCrossNatAbove (𝟙 z) (𝟙 w) (𝟙 y₁) (𝟙 y₂) g k)
      (sinkAcrossCrossAboveRebr z w y₁ y₂ r₂ T₂).hom (sinkAcrossCrossAboveRebr z w y₁ y₂ r T).hom := by
  rw [sinkAcrossCrossAboveRebr_cell, sinkAcrossCrossAboveRebr_cell]
  simp only [Cell.eval, Word.eval, Obj.eval]
  unfold longCrossNatAbove pairCrossNatR
  refine IsModif.trans (IsModif.associator_inv _ _ _) ?_
  refine IsModif.trans (IsModif.whiskerRight (IsModif.trans (IsModif.associator_inv _ _ _)
    (IsModif.trans (IsModif.whiskerRight (tensorLeftComp_isModif z _ _) _)
      (IsModif.trans (IsModif.associator_inv _ _ _) (IsModif.associator_inv _ _ _)))) _) ?_
  refine IsModif.trans (IsModif.associator _ _ _) ?_
  exact IsModif.whiskerLeft _ (IsModif.associator _ _ _)

/-- **The sink-across-crossing brick "above" is natural in the strands** `(r, T)`: along `g : r ⟶ r₂`, `k : T ⟶ T₂`, the
two instances of `sinkAcrossCrossAbove` satisfy the modification axiom from the letter through `U_z ⊗ (U_w ⊗ sink)` (the
carry under `z`, `w`) then across `⟦z ▷ (w r)⟧` (`pairCrossNat`), to the letter across `⟦z ▷ (w y₁ y₂ r)⟧`
(`longCrossNatAbove`) then through the sink under `w` (the carry past `g ⊗ (U_z ⊗ k)`). Factor by factor
(`IsModif.bicategoricalIsoComp`): `sinkAcrossCrossAbove_regroup_isModif_strand`, `sinkAcrossCrossAboveTr_isModif_strand`,
`sinkAcrossCrossAbove_unregroup_isModif_strand`, `sinkAcrossCrossAboveRebr_isModif_strand`; the structural cells by
coherence. -/
theorem sinkAcrossCrossAbove_isModif_strand (z w : B) (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : r ⟶ r₂) (k : T ⟶ T₂) :
    IsModif (compNat (tlComp₂₂ z (tlComp₂₂ w (sinkBottomPast F (g ⊗ₘ k)))) (pairCrossNat (𝟙 z) (𝟙 w) g k))
      (compNat (longCrossNatAbove (𝟙 z) (𝟙 w) (𝟙 y₁) (𝟙 y₂) g k) (tlComp₂₂ w (sinkBottomPast F (g ⊗ₘ (𝟙 z ⊗ₘ k)))))
      (sinkAcrossCrossAbove z w F r₂ T₂).hom (sinkAcrossCrossAbove z w F r T).hom := by
  simp only [tlComp₂₂_eq_whiskerNatLeft]
  unfold sinkAcrossCrossAbove
  have hF1 := sinkAcrossCrossAbove_regroup_isModif_strand z w F g k
  have hF2 := IsModif.whiskerLeft
    (whiskerNatLeft (𝟙 z) (whiskerNatLeft (𝟙 w)
      (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g k)) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) k))))
    (sinkAcrossCrossAboveTr_isModif_strand z w F g k)
  have hF3 := IsModif.whiskerLeft
    (whiskerNatLeft (𝟙 z) (whiskerNatLeft (𝟙 w)
      (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) g k)) (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ g) k))))
    (IsModif.whiskerLeft (pairCrossNatR (𝟙 z) (𝟙 w) (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ g)) k)
      (sinkAcrossCrossAbove_unregroup_isModif_strand z w F g k))
  have hF4 := IsModif.whiskerRight (sinkAcrossCrossAboveRebr_isModif_strand z w g k)
    (whiskerNatLeft (𝟙 w) (sinkBottomPast F (g ⊗ₘ (𝟙 z ⊗ₘ k))))
  refine IsModif.bicategoricalIsoComp hF1 ?_ (IsModif.bicategoricalIsoComp hF2 ?_
    (IsModif.bicategoricalIsoComp hF3 ?_ (IsModif.bicategoricalIsoComp hF4 ?_ (IsModif.id _))))
  all_goals
    unfold IsModif
    simp only [pairCrossNat, pairCrossNatR, longCrossNatAbove, compNat_hom, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp, Category.assoc]
  all_goals bicategory

end Brick

section PLetter

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The letter `P ⊗ U_{A'⊗(A'⊗A)}` rewritten to `P ⊗ t₃` (the generated crossing cells' letter form before the crossing). -/
abbrev pMu3 {A : B} (A' : B) (P : A ⟶ A) :
    P ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A)) ≅ P ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)) :=
  (tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (pRefId3 A A'))

/-- **The brick's naturality along the letter `P` on the strand `r`, with the generated letter forms**: the sink squares
carry the plain letters `P ⊗ U`, the crossing squares are the generated ones (`pairCrossNat`, `longCrossNatAbove` at the
refined identity `t₃`) conjugated by the letter rewritings `pMu3`, `pMu4`. From `sinkAcrossCrossAbove_isModif_strand` at
`(P, t₃)` by `IsModif.preWhisker`/`postWhisker` and the naturality of the carry in its letter
(`sinkBottomPast_natural_iso`). -/
theorem sinkAcrossCrossAbove_isModif_pLetter {A : B} (A' : B) (F : A ⊗ A' ⟶ unitObj B) (P : A ⟶ A) :
    IsModif
      (compNat (tlComp₂₂ A (tlComp₂₂ A' (sinkBottomPast F (P ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A))))))
        (whiskerLeftIso (pairCross A A' A (A' ⊗ (A' ⊗ A))) (tlWhisk A' (pMu4 A' P)) ≪≫
          (pairCrossNat (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫
          whiskerRightIso (tlWhisk A (tlWhisk A' (pMu3 A' P))).symm (pairCross A A' A (A' ⊗ (A' ⊗ A)))).symm)
      (compNat
        (whiskerLeftIso ((((𝟙 A ⊗ₘ ((𝟙 A' ⊗ₘ ((𝟙 A ⊗ₘ assocInv A' A (A' ⊗ (A' ⊗ A))) ≫ assocInv A (A' ⊗ A) (A' ⊗ (A' ⊗ A)))) ≫ assocInv A' (A ⊗ (A' ⊗ A)) (A' ⊗ (A' ⊗ A)))) ≫ assocInv A (A' ⊗ (A ⊗ (A' ⊗ A))) (A' ⊗ (A' ⊗ A))) ≫ (braid A (A' ⊗ (A ⊗ (A' ⊗ A))) ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A)))) ≫ (assoc (A' ⊗ (A ⊗ (A' ⊗ A))) A (A' ⊗ (A' ⊗ A)) ≫ (assoc A' (A ⊗ (A' ⊗ A)) (A ⊗ (A' ⊗ (A' ⊗ A))) ≫ (𝟙 A' ⊗ₘ (assoc A (A' ⊗ A) (A ⊗ (A' ⊗ (A' ⊗ A))) ≫ (𝟙 A ⊗ₘ assoc A' A (A ⊗ (A' ⊗ (A' ⊗ A))))))))) (tlWhisk A' (tlWhisk A (tlWhisk A' (pMu4 A' P)))) ≪≫
          (longCrossNatAbove (𝟙 A) (𝟙 A') (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫
          whiskerRightIso (tlWhisk A (tlWhisk A' (tlWhisk A (tlWhisk A' (pMu3 A' P))))).symm ((((𝟙 A ⊗ₘ ((𝟙 A' ⊗ₘ ((𝟙 A ⊗ₘ assocInv A' A (A' ⊗ (A' ⊗ A))) ≫ assocInv A (A' ⊗ A) (A' ⊗ (A' ⊗ A)))) ≫ assocInv A' (A ⊗ (A' ⊗ A)) (A' ⊗ (A' ⊗ A)))) ≫ assocInv A (A' ⊗ (A ⊗ (A' ⊗ A))) (A' ⊗ (A' ⊗ A))) ≫ (braid A (A' ⊗ (A ⊗ (A' ⊗ A))) ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A)))) ≫ (assoc (A' ⊗ (A ⊗ (A' ⊗ A))) A (A' ⊗ (A' ⊗ A)) ≫ (assoc A' (A ⊗ (A' ⊗ A)) (A ⊗ (A' ⊗ (A' ⊗ A))) ≫ (𝟙 A' ⊗ₘ (assoc A (A' ⊗ A) (A ⊗ (A' ⊗ (A' ⊗ A))) ≫ (𝟙 A ⊗ₘ assoc A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))))))).symm
        (tlComp₂₂ A' (sinkBottomPast F (P ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A' ⊗ A)))))))
      (sinkAcrossCrossAbove A A' F A (A' ⊗ (A' ⊗ A))).hom (sinkAcrossCrossAbove A A' F A (A' ⊗ (A' ⊗ A))).hom := by
  have h := sinkAcrossCrossAbove_isModif_strand A A' F P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))
  have h' := (h.preWhisker (tlWhisk A (tlWhisk A' (tlWhisk A (tlWhisk A' (pMu3 A' P)))))).postWhisker
    (tlWhisk A' (pMu4 A' P)).symm
  have hNat₁ : whiskerRightIso (tlWhisk A (tlWhisk A' (tlWhisk A (tlWhisk A' (pMu3 A' P))))) _ ≪≫
        tlComp₂₂ A (tlComp₂₂ A' (sinkBottomPast F (P ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))))) =
      tlComp₂₂ A (tlComp₂₂ A' (sinkBottomPast F (P ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A))))) ≪≫
        whiskerLeftIso _ (tlWhisk A (tlWhisk A' (pMu3 A' P))) := by
    rw [← tlComp₂₂_whiskerRightIso_trans, ← tlComp₂₂_whiskerRightIso_trans, sinkBottomPast_natural_iso,
      tlComp₂₂_trans_whiskerLeftIso, tlComp₂₂_trans_whiskerLeftIso]
  have hNat₂ : tlComp₂₂ A' (sinkBottomPast F (P ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))))) ≪≫
        whiskerLeftIso _ (tlWhisk A' (pMu4 A' P)).symm =
      whiskerRightIso (tlWhisk A' (tlWhisk A (tlWhisk A' (pMu4 A' P)))).symm _ ≪≫
        tlComp₂₂ A' (sinkBottomPast F (P ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A' ⊗ A))))) := by
    have e₁ := congrArg (tlComp₂₂ A') (sinkBottomPast_natural_iso F (pMu4 A' P))
    rw [tlComp₂₂_whiskerRightIso_trans, tlComp₂₂_trans_whiskerLeftIso] at e₁
    have e := congrArg Iso.hom e₁
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at e
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [← cancel_epi ((tlWhisk A' (tlWhisk A (tlWhisk A' (pMu4 A' P)))).hom ▷ _), hom_inv_whiskerRight_assoc,
      ← Category.assoc, e, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  refine h'.congr_sq ?_ ?_
  · rw [Iso.trans_assoc, compNat_whiskerLeft, compNat_whiskerRight, hNat₁, compNat_conj_middle]
    congr 1
    ext
    simp
  · rw [Iso.trans_assoc, compNat_whiskerLeft, compNat_whiskerRight, hNat₂, ← compNat_conj_middle]
    congr 1

end PLetter

end MonoidalBicategory

end Cattrace

