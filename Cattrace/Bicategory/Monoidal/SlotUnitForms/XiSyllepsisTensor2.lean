import Cattrace.Bicategory.Monoidal.SlotUnitForms.XiNormalForm
import Cattrace.Bicategory.Monoidal.SlotUnitForms.JumpBundleOver

/-!
# The syllepsis of a strand against a bundle, in the transport vocabulary (frozen statement, G3 → G2)

`syllepsis_tensor_rebrConj` (XiNormalForm) splits the bundle syllepsis `ν_{U⊗T,Z}` (the bundle in the FIRST variable) into
`S₁(U,T,Z)`, `R₁(Z,U,T)` and the single syllepses `ν_{U,Z} ⊗ T`, `U ⊗ ν_{T,Z}`; it comes from the sylleptic axiom
`syllepsis_hexS` through Jump's `syllepsis_tensor_var₁`. This module states its twin for the bundle in the SECOND variable:
`ν_{Z,U⊗T}` in a context is `R₁(Z,U,T)` on the first crossing, `S₁(U,T,Z)` on the second, then `U ⊗ ν_{Z,T}` (inner) and
`ν_{Z,U} ⊗ T` (outer), all bookkeeping absorbed. The brick `lcp22NB1` (M22_N1, G3 worker on `nb_beta_eq`) needs it to split
the bundle syllepsis `ν_{(y₁ y₂),(z₁ z₂)}` of the full twist of two pairs down to the four single syllepses (the first-variable
split leaves `ν_{y₁,(z₁ z₂)}` and `ν_{y₂,(z₁ z₂)}`, bundles in the second variable).

PROOF (route, mirroring Jump for `var₁` and `syllepsis_tensor_rebrConj`). The axiom `SyllepticMonoidalBicategory.syllepsis_hexR
Z U T` writes `hexR Z U T` as `a ◁ (syllepsisMate Z (U ⊗ T) ▷ a)`, `hexSRev U T Z`, `(syllepsisMate Z U).symm ⊗ T` and
`U ⊗ (syllepsisMate Z T).symm` pasted (Sylleptic.lean l.180): solved for `ν_{Z,U⊗T}` it is the split
`syllepsisVar₂Split Z u t : braid Z (u ⊗ t) ≫ braid (u ⊗ t) Z ≅ 𝟙 (Z ⊗ (u ⊗ t))` :=
  `whiskerRightIso (hexRVar₁ Z u t) (braid (u ⊗ t) Z) ≪⊗≫ whiskerLeftIso (wR₁Tgt-1-cell) (hexSVar₁ u t Z) ≪⊗≫`
  (the counit of `a_{u,t,Z}` on `a•_{u,t,Z} ⊙ a_{u,t,Z}` in the middle) `≪⊗≫ (u ◁ ν_{Z,t})` whiskered `≪⊗≫` (the unit of
  `a_{u,Z,t}` backwards on `a_{u,Z,t} ⊙ a•_{u,Z,t}`) `≪⊗≫ (ν_{Z,u} ▷ t)` whiskered `≪⊗≫` (the counit of `a_{Z,u,t}`)
— the twin of Jump's `syllepsisVar₁Split` (Jump.lean l.752) — and `syllepsis_tensor_var₂ : syllepsis Z (u ⊗ t) =
syllepsisVar₂Split Z u t` is proved as `syllepsis_tensor_var₁` (Jump l.1114): the mates demated (`hexRVar₁_demate`,
`hexSVarFirst_demate`-type lemmas for `hexSRev`, `syllepsisMate` against `ν` by the adjunction of `b` with `b•`, Jump l.780-822),
the frame cancelled along `a_{Z,u,t}` (`eq_of_assocInv_whiskerLeft_eq`-type, Jump l.769), `bicategory` for the coherence.
Then `syllepsis_tensor₂_rebrConj` is packaged exactly as `syllepsis_tensor_rebrConj` (XiNormalForm l.1091): `ext`, the outer
`rebr`s cancelled (`rebr_hom_trans`, `cancel_epi`, `cancel_mono`), the station `rebr`s replaced by explicit cells
(`rebr_eq_cell (st2Cell_i …)`, cells of `Cell.compAssoc`, `Cell.compL/compR`, `Cell.assocUnit/assocCounit`, `Cell.whiskerLId`,
`Cell.whiskerRId`, `Cell.idComp`), `rw [syllepsis_tensor_var₂]`, `simp only [Cell.eval, ctxIso, tlW, trW, …]`, `bicategory`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

open BraidedMonoidalBicategory

section SyllepsisTensor2Words

open MonoidalBicategory

variable {B : Type u} {a b : Obj B} (Z U T : Obj B) (pre : Word a (Z.tensor (U.tensor T))) (post : Word (Z.tensor (U.tensor T)) b)

/-- The words of the split of `ν_{Z,U⊗T}` in a context: stations `st2W₀` (source), `st2Wₙ` (target), the sources `st2S_i` and
targets `st2M_i`/`st2T₄` of the four framed atoms. -/
abbrev st2W₀ : Word a b := pre.comp (((Word.braid Z (U.tensor T)).comp (Word.braid (U.tensor T) Z)).comp post)
abbrev st2S₁ : Word a b := pre.comp ((Word.braid Z (U.tensor T)).comp ((Word.braid (U.tensor T) Z).comp post))
abbrev st2M₁ : Word a b := pre.comp ((wR₁Tgt Z U T).comp ((Word.braid (U.tensor T) Z).comp post))
abbrev st2S₂ : Word a b := (pre.comp (wR₁Tgt Z U T)).comp ((Word.braid (U.tensor T) Z).comp post)
abbrev st2M₂ : Word a b := (pre.comp (wR₁Tgt Z U T)).comp ((wS₁Tgt U T Z).comp post)
/-- The context of the inner syllepsis `U ⊗ ν_{Z,T}`: `a•_{Z,U,T} ⊙ (b_{Z,U} ⊗ T) ⊙ a_{U,Z,T}` before,
`a•_{U,Z,T} ⊙ (b_{U,Z} ⊗ T) ⊙ a_{Z,U,T}` after. -/
abbrev st2Pre₃ : Word a (U.tensor (Z.tensor T)) :=
  pre.comp ((Word.assocInv Z U T).comp ((Word.whiskerR (Word.braid Z U) T).comp (Word.assoc U Z T)))
abbrev st2Post₃ : Word (U.tensor (Z.tensor T)) b :=
  ((Word.assocInv U Z T).comp ((Word.whiskerR (Word.braid U Z) T).comp (Word.assoc Z U T))).comp post
abbrev st2S₃ : Word a b :=
  (st2Pre₃ Z U T pre).comp ((Word.whiskerL U ((Word.braid Z T).comp (Word.braid T Z))).comp (st2Post₃ Z U T post))
abbrev st2M₃ : Word a b :=
  (st2Pre₃ Z U T pre).comp ((Word.whiskerL U (Word.id (Z.tensor T))).comp (st2Post₃ Z U T post))
/-- The context of the outer syllepsis `ν_{Z,U} ⊗ T`: `a•_{Z,U,T}` before, `a_{Z,U,T}` after. -/
abbrev st2S₄ : Word a b :=
  (pre.comp (Word.assocInv Z U T)).comp ((Word.whiskerR ((Word.braid Z U).comp (Word.braid U Z)) T).comp ((Word.assoc Z U T).comp post))
abbrev st2T₄ : Word a b :=
  (pre.comp (Word.assocInv Z U T)).comp ((Word.whiskerR (Word.id (Z.tensor U)) T).comp ((Word.assoc Z U T).comp post))
abbrev st2Wₙ : Word a b := pre.comp ((Word.id (Z.tensor (U.tensor T))).comp post)

theorem braids_st2S₁ : (st2W₀ Z U T pre post).braids = (st2S₁ Z U T pre post).braids := by
  simp only [Word.braids, Word.braidsAux, Obj.strands, List.append_assoc]
theorem braids_st2S₂ : (st2M₁ Z U T pre post).braids = (st2S₂ Z U T pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_st2S₃ : (st2M₂ Z U T pre post).braids = (st2S₃ Z U T pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_st2S₄ : (st2M₃ Z U T pre post).braids = (st2S₄ Z U T pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.append_assoc, List.nil_append, List.append_nil]
theorem braids_st2T₄ : (st2T₄ Z U T pre post).braids = (st2Wₙ Z U T pre post).braids := by
  simp only [Word.braids, Word.braidsAux, List.nil_append, List.append_nil]

end SyllepsisTensor2Words

section SyllepsisTensor2Cells

open MonoidalBicategory

variable {B : Type u} {a b : Obj B} (Z U T : Obj B) (pre : Word a (Z.tensor (U.tensor T))) (post : Word (Z.tensor (U.tensor T)) b)

/-- The letters of the two hexagon targets. -/
abbrev st2bR : Word (Obj.tensor (Z.tensor U) T) (Obj.tensor (U.tensor Z) T) := Word.whiskerR (Word.braid Z U) T
abbrev st2bR' : Word (Obj.tensor (U.tensor Z) T) (Obj.tensor (Z.tensor U) T) := Word.whiskerR (Word.braid U Z) T
abbrev st2bL : Word (Obj.tensor U (Z.tensor T)) (Obj.tensor U (T.tensor Z)) := Word.whiskerL U (Word.braid Z T)
abbrev st2bL' : Word (Obj.tensor U (T.tensor Z)) (Obj.tensor U (Z.tensor T)) := Word.whiskerL U (Word.braid T Z)
/-- The rest after the inner syllepsis, flat and bracketed as in `st2Post₃`. -/
abbrev st2R₂ : Word (U.tensor (Z.tensor T)) b :=
  (Word.assocInv U Z T).comp ((st2bR' Z U T).comp ((Word.assoc Z U T).comp post))
abbrev st2R₃ : Word (Obj.tensor (U.tensor Z) T) b := (st2bR' Z U T).comp ((Word.assoc Z U T).comp post)
abbrev st2Q : Word (Obj.tensor (Z.tensor U) T) b := (Word.assoc Z U T).comp post

/-- The bookkeeping cells of the split, between its stations. -/
def st2Cell₀ : Cell (st2W₀ Z U T pre post) (st2S₁ Z U T pre post) :=
  Cell.compL pre (Cell.compAssoc (Word.braid Z (U.tensor T)) (Word.braid (U.tensor T) Z) post)
def st2Cell₁ : Cell (st2M₁ Z U T pre post) (st2S₂ Z U T pre post) :=
  Cell.symm (Cell.compAssoc pre (wR₁Tgt Z U T) ((Word.braid (U.tensor T) Z).comp post))
/-- `S₁(U,T,Z)`'s target after `post`, flattened. -/
def st2CellA : Cell ((wS₁Tgt U T Z).comp post)
    ((Word.assoc U T Z).comp ((st2bL' Z U T).comp (st2R₂ Z U T post))) :=
  Cell.trans (Cell.compAssoc (Word.assoc U T Z) _ post)
    (Cell.compL (Word.assoc U T Z) (Cell.trans (Cell.compAssoc (st2bL' Z U T) _ post)
      (Cell.compL (st2bL' Z U T) (Cell.trans (Cell.compAssoc (Word.assocInv U Z T) _ post)
        (Cell.compL (Word.assocInv U Z T) (Cell.compAssoc (st2bR' Z U T) (Word.assoc Z U T) post))))))
/-- The counit of `a_{U,T,Z}` in the middle. -/
def st2CellB : Cell ((Word.assocInv U T Z).comp ((Word.assoc U T Z).comp ((st2bL' Z U T).comp (st2R₂ Z U T post))))
    ((st2bL' Z U T).comp (st2R₂ Z U T post)) :=
  Cell.trans (Cell.symm (Cell.compAssoc (Word.assocInv U T Z) (Word.assoc U T Z) _))
    (Cell.trans (Cell.compR (Cell.assocCounit U T Z) _) (Cell.idComp _))
/-- The two inner crossings merged under `U`. -/
def st2CellC : Cell ((st2bL Z U T).comp ((st2bL' Z U T).comp (st2R₂ Z U T post)))
    ((Word.whiskerL U ((Word.braid Z T).comp (Word.braid T Z))).comp (st2R₂ Z U T post)) :=
  Cell.trans (Cell.symm (Cell.compAssoc (st2bL Z U T) (st2bL' Z U T) _))
    (Cell.compR (Cell.whiskerLComp U (Word.braid Z T) (Word.braid T Z)) _)
/-- The rest bracketed as `st2Post₃`. -/
def st2CellD : Cell (st2R₂ Z U T post) (st2Post₃ Z U T post) :=
  Cell.trans (Cell.compL (Word.assocInv U Z T) (Cell.symm (Cell.compAssoc (st2bR' Z U T) (Word.assoc Z U T) post)))
    (Cell.symm (Cell.compAssoc (Word.assocInv U Z T) ((st2bR' Z U T).comp (Word.assoc Z U T)) post))
def st2Cell₂ : Cell (st2M₂ Z U T pre post) (st2S₃ Z U T pre post) :=
  Cell.trans (Cell.compAssoc pre (wR₁Tgt Z U T) _)
    (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.assocInv Z U T) _ _))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (Cell.compAssoc (st2bR Z U T) _ _)))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (Cell.compL (st2bR Z U T)
        (Cell.compAssoc (Word.assoc U Z T) _ _))))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (Cell.compL (st2bR Z U T) (Cell.compL (Word.assoc U Z T)
        (Cell.compAssoc (st2bL Z U T) (Word.assocInv U T Z) _)))))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (Cell.compL (st2bR Z U T) (Cell.compL (Word.assoc U Z T)
        (Cell.compL (st2bL Z U T) (Cell.compL (Word.assocInv U T Z) (st2CellA Z U T post)))))))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (Cell.compL (st2bR Z U T) (Cell.compL (Word.assoc U Z T)
        (Cell.compL (st2bL Z U T) (st2CellB Z U T post))))))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (Cell.compL (st2bR Z U T) (Cell.compL (Word.assoc U Z T)
        (st2CellC Z U T post)))))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (Cell.compL (st2bR Z U T) (Cell.compL (Word.assoc U Z T)
        (Cell.compL (Word.whiskerL U ((Word.braid Z T).comp (Word.braid T Z))) (st2CellD Z U T post))))))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (Cell.symm (Cell.compAssoc (st2bR Z U T) (Word.assoc U Z T) _))))
    (Cell.trans (Cell.compL pre (Cell.symm (Cell.compAssoc (Word.assocInv Z U T) ((st2bR Z U T).comp (Word.assoc U Z T)) _)))
      (Cell.symm (Cell.compAssoc pre ((Word.assocInv Z U T).comp ((st2bR Z U T).comp (Word.assoc U Z T))) _))))))))))))
/-- The unit constraint `U ⊗ U_{Z⊗T} = U` removed. -/
def st2CellE : Cell ((Word.whiskerL U (Word.id (Z.tensor T))).comp (st2Post₃ Z U T post)) (st2Post₃ Z U T post) :=
  Cell.trans (Cell.compR (Cell.whiskerLId U (Z.tensor T)) _) (Cell.idComp _)
/-- `st2Post₃` flattened. -/
def st2CellF : Cell (st2Post₃ Z U T post) (st2R₂ Z U T post) :=
  Cell.trans (Cell.compAssoc (Word.assocInv U Z T) ((st2bR' Z U T).comp (Word.assoc Z U T)) post)
    (Cell.compL (Word.assocInv U Z T) (Cell.compAssoc (st2bR' Z U T) (Word.assoc Z U T) post))
/-- The unit of `a_{U,Z,T}` backwards. -/
def st2CellG : Cell ((Word.assoc U Z T).comp (st2R₂ Z U T post)) (st2R₃ Z U T post) :=
  Cell.trans (Cell.symm (Cell.compAssoc (Word.assoc U Z T) (Word.assocInv U Z T) _))
    (Cell.trans (Cell.compR (Cell.symm (Cell.assocUnit U Z T)) _) (Cell.idComp _))
/-- The two outer crossings merged over `T`. -/
def st2CellH : Cell ((st2bR Z U T).comp (st2R₃ Z U T post))
    ((Word.whiskerR ((Word.braid Z U).comp (Word.braid U Z)) T).comp (st2Q Z U T post)) :=
  Cell.trans (Cell.symm (Cell.compAssoc (st2bR Z U T) (st2bR' Z U T) _))
    (Cell.compR (Cell.whiskerRComp (Word.braid Z U) (Word.braid U Z) T) _)
def st2Cell₃ : Cell (st2M₃ Z U T pre post) (st2S₄ Z U T pre post) :=
  Cell.trans (Cell.compAssoc pre ((Word.assocInv Z U T).comp ((st2bR Z U T).comp (Word.assoc U Z T))) _)
    (Cell.trans (Cell.compL pre (Cell.compAssoc (Word.assocInv Z U T) ((st2bR Z U T).comp (Word.assoc U Z T)) _))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (Cell.compAssoc (st2bR Z U T) (Word.assoc U Z T) _)))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (Cell.compL (st2bR Z U T) (Cell.compL (Word.assoc U Z T)
        (st2CellE Z U T post)))))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (Cell.compL (st2bR Z U T) (Cell.compL (Word.assoc U Z T)
        (st2CellF Z U T post)))))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (Cell.compL (st2bR Z U T) (st2CellG Z U T post))))
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T) (st2CellH Z U T post)))
      (Cell.symm (Cell.compAssoc pre (Word.assocInv Z U T) _))))))))
def st2Cell₄ : Cell (st2T₄ Z U T pre post) (st2Wₙ Z U T pre post) :=
  Cell.trans (Cell.compAssoc pre (Word.assocInv Z U T) _)
    (Cell.trans (Cell.compL pre (Cell.compL (Word.assocInv Z U T)
        (Cell.trans (Cell.compR (Cell.whiskerRId (Z.tensor U) T) _) (Cell.idComp _))))
    (Cell.trans (Cell.compL pre (Cell.symm (Cell.compAssoc (Word.assocInv Z U T) (Word.assoc Z U T) post)))
      (Cell.compL pre (Cell.compR (Cell.assocCounit Z U T) post))))

end SyllepsisTensor2Cells

section SyllepsisTensor2

open MonoidalBicategory SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SyllepticMonoidalBicategory B] {a b : Obj B} (Z U T : Obj B)
  (pre : Word a (Z.tensor (U.tensor T))) (post : Word (Z.tensor (U.tensor T)) b)

/-- **The syllepsis of a strand against a bundle, in the transport vocabulary** (the twin of `syllepsis_tensor_rebrConj`;
statement frozen by the G3 worker on `nb_beta_eq`, the route in the module docstring): `ν_{Z,U⊗T}` in a context is `R₁(Z,U,T)`
on the first crossing, `S₁(U,T,Z)` on the second, then the single syllepses `U ⊗ ν_{Z,T}` and `ν_{Z,U} ⊗ T`, all bookkeeping
absorbed. -/
theorem syllepsis_tensor₂_rebrConj {A C : Word a b} (h₁ : A.braids = (st2W₀ Z U T pre post).braids)
    (h₂ : (st2Wₙ Z U T pre post).braids = C.braids) :
    rebrConj A C (ctxIso pre (nuW Z (U.tensor T)) post) h₁ h₂ =
      rebrConj A (st2M₁ Z U T pre post) (ctxIso pre (hexRVar₁W Z U T) ((Word.braid (U.tensor T) Z).comp post))
        (h₁.trans (braids_st2S₁ Z U T pre post)) (id rfl) ≪≫
      rebrConj (st2M₁ Z U T pre post) (st2M₂ Z U T pre post) (ctxIso (pre.comp (wR₁Tgt Z U T)) (hexSVar₁W U T Z) post)
        (braids_st2S₂ Z U T pre post) (id rfl) ≪≫
      rebrConj (st2M₂ Z U T pre post) (st2M₃ Z U T pre post)
        (ctxIso (st2Pre₃ Z U T pre) (tlW U (nuW Z T)) (st2Post₃ Z U T post)) (braids_st2S₃ Z U T pre post) (id rfl) ≪≫
      rebrConj (st2M₃ Z U T pre post) C (ctxIso (pre.comp (Word.assocInv Z U T)) (trW (nuW Z U) T) ((Word.assoc Z U T).comp post))
        (braids_st2S₄ Z U T pre post) ((braids_st2T₄ Z U T pre post).trans h₂) := by
  have hν : nuW Z (U.tensor T) = syllepsisVar₁SplitR U.eval T.eval Z.eval := syllepsis_tensor_var₁R U.eval T.eval Z.eval
  ext
  simp only [Iso.trans_hom, rebrConj_hom, rebr_hom_self, Category.comp_id, Category.assoc]
  rw [← rebr_hom_trans (st2T₄ Z U T pre post) (st2Wₙ Z U T pre post) C (braids_st2T₄ Z U T pre post) h₂]
  rw [← rebr_hom_trans_assoc A (st2W₀ Z U T pre post) (st2S₁ Z U T pre post) h₁ (braids_st2S₁ Z U T pre post)]
  rw [cancel_epi]
  simp only [← Category.assoc]
  rw [cancel_mono]
  simp only [Category.assoc]
  erw [rebr_eq_cell (st2Cell₀ Z U T pre post) _, rebr_eq_cell (st2Cell₁ Z U T pre post) _,
    rebr_eq_cell (st2Cell₂ Z U T pre post) _, rebr_eq_cell (st2Cell₃ Z U T pre post) _,
    rebr_eq_cell (st2Cell₄ Z U T pre post) _]
  rw [hν]
  simp only [st2Cell₀, st2Cell₁, st2Cell₂, st2Cell₃, st2Cell₄, st2CellA, st2CellB, st2CellC, st2CellD, st2CellE, st2CellF,
    st2CellG, st2CellH, Cell.eval, ctxIso, trW, tlW, syllepsisVar₁SplitR,
    bicategoricalIsoComp, BicategoricalCoherence.refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.left_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, whiskerRightEquivCounit, whiskerLeftEquivCounit]
  dsimp only [Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, Word.eval, Obj.eval]
  bicategory

end SyllepsisTensor2

end Cattrace
