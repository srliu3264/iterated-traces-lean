import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiYangBaxterZam
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkUnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcCarry

/-!
# The transport of a braiding along a block crossing is the interchange atom (frozen statement, G3 → G2)

G4's bricks write the passage of a braiding `b_{X,Y}` (on the hole of a one-hole word) across a block crossing
`a• ⊙ (b_{P,Q} ⊗ hole) ⊙ a` as the pseudonaturality cell `Word.transport (braid X Y) w` of the three-letter hole word
`w = a•_{P,Q,•} ⊙ (b_{P,Q} ▷ •) ⊙ a_{Q,P,•}` (`ThreeFoldBraidCompat.Words`). In the transport vocabulary of `XiNormalForm`
this cell is the interchange atom `icW' b_{P,Q} b_{X,Y}` (`blockInterchange (braid P Q) (braid X Y)`) in the context
`a•_{P,Q,X⊗Y} ⊙ _ ⊙ a_{Q,P,Y⊗X}`, framed by bookkeeping (`rebrConj`). `transport_braid_block` states this; the brick
`lcp22NB1` (M22_N1, G3 worker on `nb_beta_eq`) uses it on its three `Word.transport (braid …)` factors.

PROOF (route). `Word.transport` on the three-letter word is, by `rfl` (as `transport_crossJW_eq` in `BoxAcrossCross`),
`compNat (compNat (assocInvNat (𝟙 P) (𝟙 Q) (braid X Y)) (whiskerNatRight (braidNat (𝟙 P) (𝟙 Q)) (braid X Y)))
  (assocNat (𝟙 Q) (𝟙 P) (braid X Y))`
(`Obj.hom (braid X Y)` of the hole strands reduces to `𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X Y)` etc.). The three squares:
* `assocInvNat (𝟙 P) (𝟙 Q) k = (Cell.assocInvNatR (Obj.atom P) (Obj.atom Q) (Word.braid X Y)).eval ≪≫
    whiskerLeftIso (assocInv P Q _) (tensorIsoL ((tensorFun B).mapId (P, Q)) k).symm` (`Cell.eval`, Words.lean l.252);
* `whiskerNatRight (braidNat (𝟙 P) (𝟙 Q)) k` is `whiskerNatRight_braidNat_id_id P Q k` (XiYangBaxter l.105): the unit constraint
  `tensorIsoL (mapId (P,Q)) k` whiskered, `blockInterchange (braid P Q) k`, the inverse unit constraint `tensorIsoL (mapId (Q,P)) k`
  whiskered (`Iso.ext`);
* `assocNat (𝟙 Q) (𝟙 P) k = whiskerRightIso (tensorIsoL (mapId (Q,P)) k) (assoc _ _ _) ≪≫ (Cell.assocNatR (Obj.atom Q) (Obj.atom P)
    (Word.braid X Y)).eval` (`Cell.eval` l.245; `tensorIsoL φ.symm k = (tensorIsoL φ k).symm` by `Iso.ext rfl`).
The unit constraints cancel between adjacent squares: `compNat_cancel_mid` (UnitCarry l.518) in the inner `compNat`, then
`compNat_conj_last` (SrcCarry l.215) to move the trailing `whiskerLeftIso _ φ.symm` out of the inner square and `compNat_cancel_mid'`
(SinkUnitCarry l.58) against the leading `whiskerRightIso φ _` of `assocNat`. What remains is
`compNat (compNat C₁.eval (blockInterchange (braid P Q) (braid X Y))) C₃.eval` with `C₁ C₃` formal cells: `compNat` is
associators and whiskerings (`compNat`), `blockInterchange … = rebrConj (icSrc u v) (icTgt u v) (icW' u v)`
(`blockInterchange_rebrConj`), `C.eval = rebr … (rebr_eq_cell C h).symm`, associators `α_ u.eval v.eval w.eval = rebr …`
(`associator_eq_rebr`, Jump), whiskerings of `rebr`/`rebrConj` (`rebr_compL`, `rebr_compR`, `rebrConj_whiskerLeft`,
`rebrConj_whiskerRight`), merged by `rebr_trans_rebrConj`, `rebrConj_trans_rebr`, `rebrConj_conj`; the inner
`whiskerRightIso (whiskerLeftIso aI IC) a` becomes `ctxIso aI IC a` through the associator (`rebrConj_wl_pad`, `rebrConj_ctx_nest`
or `associator_naturality_middle` at the hom level). Alternatively at the hom level: `ext`, every `rebr` replaced by an explicit
`Cell` (`rebr_eq_cell (Cell.trans …) _` as in `icW_natural_left_rebrConj`), `simp only [Cell.eval, compNat, …]`,
`whiskerNatRight_braidNat_id_id`, then `bicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open MonoidalBicategory BraidedMonoidalBicategory

section TransportBlock

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The three-letter hole word `a•_{P,Q,•} ⊙ (b_{P,Q} ▷ •) ⊙ a_{Q,P,•}`: the pair `(P, Q)` crosses the hole. -/
abbrev tbHoleW (P Q : B) :
    Word ((Obj.atom (some P)).tensor ((Obj.atom (some Q)).tensor (Obj.atom (none : Option B))))
      ((Obj.atom (some Q)).tensor ((Obj.atom (some P)).tensor (Obj.atom (none : Option B)))) :=
  ((Word.assocInv (Obj.atom (some P)) (Obj.atom (some Q)) (Obj.atom none)).comp
      ((Word.braid (Obj.atom (some P)) (Obj.atom (some Q))).whiskerR (Obj.atom none))).comp
    (Word.assoc (Obj.atom (some Q)) (Obj.atom (some P)) (Obj.atom none))

/-- The source word of the transport: the braiding on the hole strands, then the block crossing. -/
abbrev tbSrcW (P Q X Y : B) :
    Word ((Obj.atom P).tensor ((Obj.atom Q).tensor ((Obj.atom X).tensor (Obj.atom Y))))
      ((Obj.atom Q).tensor ((Obj.atom P).tensor ((Obj.atom Y).tensor (Obj.atom X)))) :=
  (Word.whiskerL (Obj.atom P) (Word.whiskerL (Obj.atom Q) (Word.braid (Obj.atom X) (Obj.atom Y)))).comp
    (((Word.assocInv (Obj.atom P) (Obj.atom Q) ((Obj.atom Y).tensor (Obj.atom X))).comp
        (Word.whiskerR (Word.braid (Obj.atom P) (Obj.atom Q)) ((Obj.atom Y).tensor (Obj.atom X)))).comp
      (Word.assoc (Obj.atom Q) (Obj.atom P) ((Obj.atom Y).tensor (Obj.atom X))))

/-- The target word of the transport: the block crossing, then the braiding on the hole strands. -/
abbrev tbTgtW (P Q X Y : B) :
    Word ((Obj.atom P).tensor ((Obj.atom Q).tensor ((Obj.atom X).tensor (Obj.atom Y))))
      ((Obj.atom Q).tensor ((Obj.atom P).tensor ((Obj.atom Y).tensor (Obj.atom X)))) :=
  (((Word.assocInv (Obj.atom P) (Obj.atom Q) ((Obj.atom X).tensor (Obj.atom Y))).comp
        (Word.whiskerR (Word.braid (Obj.atom P) (Obj.atom Q)) ((Obj.atom X).tensor (Obj.atom Y)))).comp
      (Word.assoc (Obj.atom Q) (Obj.atom P) ((Obj.atom X).tensor (Obj.atom Y)))).comp
    (Word.whiskerL (Obj.atom Q) (Word.whiskerL (Obj.atom P) (Word.braid (Obj.atom X) (Obj.atom Y))))

/-- The context of the interchange: `a•_{P,Q,X⊗Y}` before, `a_{Q,P,Y⊗X}` after. -/
abbrev tbPre (P Q X Y : B) := Word.assocInv (Obj.atom P) (Obj.atom Q) ((Obj.atom X).tensor (Obj.atom Y))
abbrev tbPost (P Q X Y : B) := Word.assoc (Obj.atom Q) (Obj.atom P) ((Obj.atom Y).tensor (Obj.atom X))

omit [Bicategory B] [BraidedMonoidalBicategory B] in
theorem braids_tbSrc (P Q X Y : B) :
    (tbSrcW P Q X Y).braids =
      ((tbPre P Q X Y).comp ((icSrc (Word.braid (Obj.atom P) (Obj.atom Q)) (Word.braid (Obj.atom X) (Obj.atom Y))).comp
        (tbPost P Q X Y))).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]

omit [Bicategory B] [BraidedMonoidalBicategory B] in
theorem braids_tbTgt (P Q X Y : B) :
    ((tbPre P Q X Y).comp ((icTgt (Word.braid (Obj.atom P) (Obj.atom Q)) (Word.braid (Obj.atom X) (Obj.atom Y))).comp
        (tbPost P Q X Y))).braids = (tbTgtW P Q X Y).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.nil_append, List.append_nil]

/-- The bookkeeping cell from the source word of the transport to the interchange word in its context: the braiding on
the hole strands crosses `a•_{P,Q,•}` (`Cell.assocInvNatR`), with the reassociations. -/
abbrev tb_cellSrc (P Q X Y : B) :
    Cell (tbSrcW P Q X Y)
      ((tbPre P Q X Y).comp ((icSrc (Word.braid (Obj.atom P) (Obj.atom Q)) (Word.braid (Obj.atom X) (Obj.atom Y))).comp
        (tbPost P Q X Y))) :=
  (Cell.trans (Cell.symm (Cell.compAssoc (Word.whiskerL (Obj.atom P) (Word.whiskerL (Obj.atom Q) (Word.braid (Obj.atom X) (Obj.atom Y)))) ((Word.assocInv (Obj.atom P) (Obj.atom Q) ((Obj.atom Y).tensor (Obj.atom X))).comp (Word.whiskerR (Word.braid (Obj.atom P) (Obj.atom Q)) ((Obj.atom Y).tensor (Obj.atom X)))) (Word.assoc (Obj.atom Q) (Obj.atom P) ((Obj.atom Y).tensor (Obj.atom X))))) (Cell.trans (Cell.compR (Cell.symm (Cell.compAssoc (Word.whiskerL (Obj.atom P) (Word.whiskerL (Obj.atom Q) (Word.braid (Obj.atom X) (Obj.atom Y)))) (Word.assocInv (Obj.atom P) (Obj.atom Q) ((Obj.atom Y).tensor (Obj.atom X))) (Word.whiskerR (Word.braid (Obj.atom P) (Obj.atom Q)) ((Obj.atom Y).tensor (Obj.atom X))))) (Word.assoc (Obj.atom Q) (Obj.atom P) ((Obj.atom Y).tensor (Obj.atom X)))) (Cell.trans (Cell.compR (Cell.compR (Cell.assocInvNatR (Obj.atom P) (Obj.atom Q) (Word.braid (Obj.atom X) (Obj.atom Y))) (Word.whiskerR (Word.braid (Obj.atom P) (Obj.atom Q)) ((Obj.atom Y).tensor (Obj.atom X)))) (Word.assoc (Obj.atom Q) (Obj.atom P) ((Obj.atom Y).tensor (Obj.atom X)))) (Cell.trans (Cell.compR (Cell.compAssoc (Word.assocInv (Obj.atom P) (Obj.atom Q) ((Obj.atom X).tensor (Obj.atom Y))) (Word.whiskerL ((Obj.atom P).tensor (Obj.atom Q)) (Word.braid (Obj.atom X) (Obj.atom Y))) (Word.whiskerR (Word.braid (Obj.atom P) (Obj.atom Q)) ((Obj.atom Y).tensor (Obj.atom X)))) (Word.assoc (Obj.atom Q) (Obj.atom P) ((Obj.atom Y).tensor (Obj.atom X)))) (Cell.compAssoc (Word.assocInv (Obj.atom P) (Obj.atom Q) ((Obj.atom X).tensor (Obj.atom Y))) ((Word.whiskerL ((Obj.atom P).tensor (Obj.atom Q)) (Word.braid (Obj.atom X) (Obj.atom Y))).comp (Word.whiskerR (Word.braid (Obj.atom P) (Obj.atom Q)) ((Obj.atom Y).tensor (Obj.atom X)))) (Word.assoc (Obj.atom Q) (Obj.atom P) ((Obj.atom Y).tensor (Obj.atom X))))))))

/-- The bookkeeping cell from the interchange word in its context to the target word of the transport: the braiding on
the hole strands crosses `a_{Q,P,•}` (`Cell.assocNatR`), with the reassociations. -/
abbrev tb_cellTgt (P Q X Y : B) :
    Cell ((tbPre P Q X Y).comp ((icTgt (Word.braid (Obj.atom P) (Obj.atom Q)) (Word.braid (Obj.atom X) (Obj.atom Y))).comp
        (tbPost P Q X Y)))
      (tbTgtW P Q X Y) :=
  (Cell.trans (Cell.compL (Word.assocInv (Obj.atom P) (Obj.atom Q) ((Obj.atom X).tensor (Obj.atom Y))) (Cell.compAssoc (Word.whiskerR (Word.braid (Obj.atom P) (Obj.atom Q)) ((Obj.atom X).tensor (Obj.atom Y))) (Word.whiskerL ((Obj.atom Q).tensor (Obj.atom P)) (Word.braid (Obj.atom X) (Obj.atom Y))) (Word.assoc (Obj.atom Q) (Obj.atom P) ((Obj.atom Y).tensor (Obj.atom X))))) (Cell.trans (Cell.compL (Word.assocInv (Obj.atom P) (Obj.atom Q) ((Obj.atom X).tensor (Obj.atom Y))) (Cell.compL (Word.whiskerR (Word.braid (Obj.atom P) (Obj.atom Q)) ((Obj.atom X).tensor (Obj.atom Y))) (Cell.assocNatR (Obj.atom Q) (Obj.atom P) (Word.braid (Obj.atom X) (Obj.atom Y))))) (Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv (Obj.atom P) (Obj.atom Q) ((Obj.atom X).tensor (Obj.atom Y))) (Word.whiskerR (Word.braid (Obj.atom P) (Obj.atom Q)) ((Obj.atom X).tensor (Obj.atom Y))) ((Word.assoc (Obj.atom Q) (Obj.atom P) ((Obj.atom X).tensor (Obj.atom Y))).comp (Word.whiskerL (Obj.atom Q) (Word.whiskerL (Obj.atom P) (Word.braid (Obj.atom X) (Obj.atom Y))))))) (Cell.symm (Cell.compAssoc ((Word.assocInv (Obj.atom P) (Obj.atom Q) ((Obj.atom X).tensor (Obj.atom Y))).comp (Word.whiskerR (Word.braid (Obj.atom P) (Obj.atom Q)) ((Obj.atom X).tensor (Obj.atom Y)))) (Word.assoc (Obj.atom Q) (Obj.atom P) ((Obj.atom X).tensor (Obj.atom Y))) (Word.whiskerL (Obj.atom Q) (Word.whiskerL (Obj.atom P) (Word.braid (Obj.atom X) (Obj.atom Y)))))))))

/-- The source bookkeeping cell, evaluated: its 2-cell with the 1-cells of `B` written out (definitional). -/
theorem tb_cellSrc_hom (P Q X Y : B) :
    (tb_cellSrc P Q X Y).eval.hom =
      (α_ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X Y)) (assocInv P Q (Y ⊗ X) ≫ (braid P Q ⊗ₘ 𝟙 (Y ⊗ X))) (assoc Q P (Y ⊗ X))).inv ≫
      (α_ (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X Y)) (assocInv P Q (Y ⊗ X)) (braid P Q ⊗ₘ 𝟙 (Y ⊗ X))).inv ▷ assoc Q P (Y ⊗ X) ≫
      (((assocInvNat (𝟙 P) (𝟙 Q) (braid X Y)).hom ≫
          assocInv P Q (X ⊗ Y) ◁ (tensorIsoL ((tensorFun B).mapId (P, Q)) (braid X Y)).hom) ▷ (braid P Q ⊗ₘ 𝟙 (Y ⊗ X))) ▷ assoc Q P (Y ⊗ X) ≫
      (α_ (assocInv P Q (X ⊗ Y)) (𝟙 (P ⊗ Q) ⊗ₘ braid X Y) (braid P Q ⊗ₘ 𝟙 (Y ⊗ X))).hom ▷ assoc Q P (Y ⊗ X) ≫
      (α_ (assocInv P Q (X ⊗ Y)) ((𝟙 (P ⊗ Q) ⊗ₘ braid X Y) ≫ (braid P Q ⊗ₘ 𝟙 (Y ⊗ X))) (assoc Q P (Y ⊗ X))).hom := rfl

/-- The target bookkeeping cell, evaluated: its 2-cell with the 1-cells of `B` written out (definitional). -/
theorem tb_cellTgt_hom (P Q X Y : B) :
    (tb_cellTgt P Q X Y).eval.hom =
      assocInv P Q (X ⊗ Y) ◁ (α_ (braid P Q ⊗ₘ 𝟙 (X ⊗ Y)) (𝟙 (Q ⊗ P) ⊗ₘ braid X Y) (assoc Q P (Y ⊗ X))).hom ≫
      assocInv P Q (X ⊗ Y) ◁ ((braid P Q ⊗ₘ 𝟙 (X ⊗ Y)) ◁ ((tensorIsoL ((tensorFun B).mapId (Q, P)).symm (braid X Y)).hom ▷ assoc Q P (Y ⊗ X) ≫
        (assocNat (𝟙 Q) (𝟙 P) (braid X Y)).hom)) ≫
      (α_ (assocInv P Q (X ⊗ Y)) (braid P Q ⊗ₘ 𝟙 (X ⊗ Y)) (assoc Q P (X ⊗ Y) ≫ (𝟙 Q ⊗ₘ (𝟙 P ⊗ₘ braid X Y)))).inv ≫
      (α_ (assocInv P Q (X ⊗ Y) ≫ (braid P Q ⊗ₘ 𝟙 (X ⊗ Y))) (assoc Q P (X ⊗ Y)) (𝟙 Q ⊗ₘ (𝟙 P ⊗ₘ braid X Y))).inv := rfl

/-- The interchange atom in its context, evaluated (definitional). -/
theorem tb_ctx_hom (P Q X Y : B) :
    (ctxIso (tbPre P Q X Y) (icW' (Word.braid (Obj.atom P) (Obj.atom Q)) (Word.braid (Obj.atom X) (Obj.atom Y)))
      (tbPost P Q X Y)).hom = assocInv P Q (X ⊗ Y) ◁ ((blockInterchange (braid P Q) (braid X Y)).hom ▷ assoc Q P (Y ⊗ X)) := rfl

/-- **The transport of a braiding along a block crossing is the interchange atom in its context** (statement frozen by the
G3 worker on `nb_beta_eq`; the route in the module docstring). The left side is G4's cell (its type `𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ braid X Y) ≫
… ≅ … ≫ 𝟙 Q ⊗ₘ (𝟙 P ⊗ₘ braid X Y)` is `(tbSrcW P Q X Y).eval ≅ (tbTgtW P Q X Y).eval` by unfolding `Word.fill`, `Obj.hom`,
`Word.eval`). -/
theorem transport_braid_block (P Q X Y : B) :
    Word.transport (braid X Y) (tbHoleW P Q) =
      rebrConj (tbSrcW P Q X Y) (tbTgtW P Q X Y)
        (ctxIso (tbPre P Q X Y) (icW' (Word.braid (Obj.atom P) (Obj.atom Q)) (Word.braid (Obj.atom X) (Obj.atom Y)))
          (tbPost P Q X Y))
        (braids_tbSrc P Q X Y) (braids_tbTgt P Q X Y) := by
  have h1 : Word.transport (braid X Y) (tbHoleW P Q) =
      compNat (compNat (assocInvNat (𝟙 P) (𝟙 Q) (braid X Y)) (whiskerNatRight (braidNat (𝟙 P) (𝟙 Q)) (braid X Y)))
        (assocNat (𝟙 Q) (𝟙 P) (braid X Y)) := rfl
  rw [h1]
  ext
  rw [rebrConj_hom, rebr_eq_cell (tb_cellSrc P Q X Y) (braids_tbSrc P Q X Y),
    rebr_eq_cell (tb_cellTgt P Q X Y) (braids_tbTgt P Q X Y), tb_cellSrc_hom, tb_cellTgt_hom, tb_ctx_hom]
  simp only [compNat_hom, whiskerNatRight_braidNat_id_id, tensorIsoL, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  bicategory

end TransportBlock

end Cattrace
