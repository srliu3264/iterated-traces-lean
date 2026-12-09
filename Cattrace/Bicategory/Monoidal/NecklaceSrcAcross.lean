import Cattrace.Bicategory.Monoidal.SlotUnitForms.SrcAcross

/-!
# Source moves across a crossing: the three source-across cells (SRC_ACROSS.md)

Written by `lean/.sandbox/G4/quasistrict/srcacross/mk_src_across.py` (G4 hand, 2026-10-30, for G3's stage generators): the mirrors of
`sinkAcrossCrossBottom` / `sinkAcrossCrossAbove` (NecklaceSinkMoves) for a SOURCE `S : I ⟶ z₁ ⊗ z₂`. The engine moves sources to the
front: a source inserted just AFTER the block crossing `⟦Z ▷ W⟧` (rest `T`) into the strands of `W` fires BEFORE the crossing with the
enlarged bundle `W'`. Orientation as the landed `srcAcrossWg` (SlotUnitForms/BrickSlideNat): `cross ⊙ event-after ≅ event-before ⊙ cross'`.
The crossing texts are `words.block_cross` + `wcell`, the source cells `necklace.Src.place`, so that the statements are byte-identical to
what `moves.src_across` emits (kinds `bottom`, `above`, `top`); `Z : B` is one object (a strand or a two-strand bundle `z ⊗ z'` alike).

Each cell is built as the sink cells are: the source regrouped onto one factor of the bundle (`srcRegroup` / `srcRegroupR` of
SlotUnitForms, the unit constraint `tensorIdRight`), the pseudonaturality of the crossing in that factor (`Word.transport`: `braidNat`
with the identity on `Z`, the `Tr` cells), the regrouping undone (`srcUnregroup`, `srcRegroupRInv`, `tensorLeftComp`), and the bookkeeping
`rebr` between the crossing with the regrouping associators and the canonical crossing word of the enlarged bundle (the `Rebr` cells).
Constructive, 0 sorry; `sorryAx` only through `rebr` (as the sink cells).

* `srcAcrossCrossBottom Z S r T`: `W = (r)`, the pair at the bottom of `W` → `⟦Z ▷ (z₁ z₂ r)⟧`.
* `srcAcrossCrossAbove Z w S r T`: `W = (w r)`, the pair between `w` and `r` → `⟦Z ▷ (w z₁ z₂ r)⟧`.
* `srcAcrossCrossTop Z w S T`: `W = (w)`, the pair at the top of `W` (rest `T`) → `⟦Z ▷ (w z₁ z₂)⟧`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- `srcRegroup` read backwards (the twin of `sinkUnregroup`): the block source `L•_r ⊙ (S ⊗ U_r) ⊙ a` tensored with `U_T` is the
source with the rest `r ⊗ T` followed by the re-nesting `Φ•` (`srcRegroup` and the counit `srcNestCounit` of `Φ`). -/
def srcUnregroup {z₁ z₂ : B} (S : unitObj B ⟶ z₁ ⊗ z₂) (r T : B) :
    (lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) ⊗ₘ 𝟙 T ≅
      (lunitInv (r ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ T)) ≫ ((𝟙 z₁ ⊗ₘ assocInv z₂ r T) ≫ assocInv z₁ (z₂ ⊗ r) T) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso ((lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) ⊗ₘ 𝟙 T) (srcNestCounit z₁ z₂ r T).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (srcRegroup S r T).symm ((𝟙 z₁ ⊗ₘ assocInv z₂ r T) ≫ assocInv z₁ (z₂ ⊗ r) T)

end MonoidalBicategory

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

/-- The pseudonaturality of the block crossing `⟦Z ▷ W⟧`, rest `T`, in the 1-cell on the bundle `W`: the block source
`L•_r ⊙ (S ⊗ U_r) ⊙ a : r → z₁ ⊗ (z₂ ⊗ r)` (`Word.transport`, the bundle as the hole; `braidNat (𝟙 Z) _`). -/
noncomputable def srcAcrossCrossBottomTr {z₁ z₂ : B} (Z : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (r T : B) :
    (𝟙 Z ⊗ₘ ((lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) ⊗ₘ 𝟙 T)) ≫ ((assocInv Z (z₁ ⊗ (z₂ ⊗ r)) T) ≫ (((braid Z (z₁ ⊗ (z₂ ⊗ r))) ⊗ₘ 𝟙 T) ≫ (assoc (z₁ ⊗ (z₂ ⊗ r)) Z T))) ≅
      ((assocInv Z r T) ≫ (((braid Z r) ⊗ₘ 𝟙 T) ≫ (assoc r Z T))) ≫ ((lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) :=
  Word.transport (lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r)
    (Word.comp (Word.assocInv (Obj.atom (some Z)) (Obj.atom (none : Option B)) (Obj.atom (some T))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (some Z)) (Obj.atom (none : Option B))) (Obj.atom (some T))) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some Z)) (Obj.atom (some T)))))

/-- The bookkeeping of `srcAcrossCrossBottom`: the block crossing with the regrouping associators is `⟦Z ▷ (z₁ z₂ r)⟧`. -/
noncomputable def srcAcrossCrossBottomRebr (Z z₁ z₂ r T : B) :
    ((𝟙 Z ⊗ₘ ((𝟙 z₁ ⊗ₘ (assocInv z₂ r T)) ≫ (assocInv z₁ (z₂ ⊗ r) T))) ≫ (((assocInv Z (z₁ ⊗ (z₂ ⊗ r)) T) ≫ (((braid Z (z₁ ⊗ (z₂ ⊗ r))) ⊗ₘ 𝟙 T) ≫ (assoc (z₁ ⊗ (z₂ ⊗ r)) Z T))) ≫ ((assoc z₁ (z₂ ⊗ r) (Z ⊗ T)) ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ r (Z ⊗ T)))))) ≅
      ((((𝟙 Z ⊗ₘ ((𝟙 z₁ ⊗ₘ (assocInv z₂ r T)) ≫ (assocInv z₁ (z₂ ⊗ r) T))) ≫ (assocInv Z (z₁ ⊗ (z₂ ⊗ r)) T)) ≫ ((braid Z (z₁ ⊗ (z₂ ⊗ r))) ⊗ₘ 𝟙 T)) ≫ ((assoc (z₁ ⊗ (z₂ ⊗ r)) Z T) ≫ ((assoc z₁ (z₂ ⊗ r) (Z ⊗ T)) ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ r (Z ⊗ T)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom Z) (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.assocInv (Obj.atom z₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)) (Obj.atom T)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom Z) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r))) (Obj.atom T)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom Z) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)))) (Obj.atom T)) (Word.assoc (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r))) (Obj.atom Z) (Obj.atom T)))) (Word.comp (Word.assoc (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)) (Obj.tensor (Obj.atom Z) (Obj.atom T))) (Word.whiskerL (Obj.atom z₁) (Word.assoc (Obj.atom z₂) (Obj.atom r) (Obj.tensor (Obj.atom Z) (Obj.atom T)))))))
    (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom Z) (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.assocInv (Obj.atom z₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)) (Obj.atom T)))) (Word.assocInv (Obj.atom Z) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r))) (Obj.atom T))) (Word.whiskerR (Word.braid (Obj.atom Z) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)))) (Obj.atom T))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r))) (Obj.atom Z) (Obj.atom T)) (Word.comp (Word.assoc (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)) (Obj.tensor (Obj.atom Z) (Obj.atom T))) (Word.whiskerL (Obj.atom z₁) (Word.assoc (Obj.atom z₂) (Obj.atom r) (Obj.tensor (Obj.atom Z) (Obj.atom T)))))))

/-- **A source at the bottom of the braided bundle, across the crossing** (kind `bottom` of `moves.src_across`): the source on
`(z₁, z₂)` inserted at the bottom of `W = (r)` after the crossing `⟦Z ▷ r⟧` fires before the crossing `⟦Z ▷ (z₁ z₂ r)⟧` instead
(`srcRegroup`, `Word.transport`, `srcUnregroup`, the bookkeeping `rebr`). -/
noncomputable def srcAcrossCrossBottom {z₁ z₂ : B} (Z : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (r T : B) :
    (((assocInv Z r T) ≫ ((braid Z r) ⊗ₘ 𝟙 T)) ≫ (assoc r Z T)) ≫ (lunitInv (r ⊗ (Z ⊗ T)) ≫ (S ⊗ₘ 𝟙 (r ⊗ (Z ⊗ T))) ≫ assoc z₁ z₂ (r ⊗ (Z ⊗ T))) ≅
      (𝟙 Z ⊗ₘ (lunitInv (r ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ T))) ≫ ((((𝟙 Z ⊗ₘ ((𝟙 z₁ ⊗ₘ (assocInv z₂ r T)) ≫ (assocInv z₁ (z₂ ⊗ r) T))) ≫ (assocInv Z (z₁ ⊗ (z₂ ⊗ r)) T)) ≫ ((braid Z (z₁ ⊗ (z₂ ⊗ r))) ⊗ₘ 𝟙 T)) ≫ ((assoc (z₁ ⊗ (z₂ ⊗ r)) Z T) ≫ ((assoc z₁ (z₂ ⊗ r) (Z ⊗ T)) ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ r (Z ⊗ T)))))) :=
  whiskerLeftIso (((assocInv Z r T) ≫ ((braid Z r) ⊗ₘ 𝟙 T)) ≫ (assoc r Z T))
      (srcRegroup S r (Z ⊗ T) ≪≫ whiskerRightIso (tensorIdRight (lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) Z T).symm (assoc z₁ (z₂ ⊗ r) (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ T)))) ≪⊗≫
    whiskerRightIso (srcAcrossCrossBottomTr Z S r T).symm (assoc z₁ (z₂ ⊗ r) (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ T))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (tlWhisk Z (srcUnregroup S r T) ≪≫
        (tensorLeftComp Z (lunitInv (r ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ T)) ((𝟙 z₁ ⊗ₘ assocInv z₂ r T) ≫ assocInv z₁ (z₂ ⊗ r) T)).symm) ((assocInv Z (z₁ ⊗ (z₂ ⊗ r)) T) ≫ (((braid Z (z₁ ⊗ (z₂ ⊗ r))) ⊗ₘ 𝟙 T) ≫ (assoc (z₁ ⊗ (z₂ ⊗ r)) Z T)))) (assoc z₁ (z₂ ⊗ r) (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ T))) ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ (lunitInv (r ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ T))) (srcAcrossCrossBottomRebr Z z₁ z₂ r T) ≪⊗≫ Iso.refl _

/-- The pseudonaturality of `⟦Z ▷ (w ⊗ W)⟧`, rest `T`, in the 1-cell on the bundle `W` above the strand `w` (`Word.transport`). -/
noncomputable def srcAcrossCrossAboveTr {z₁ z₂ : B} (Z w : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (r T : B) :
    (𝟙 Z ⊗ₘ (𝟙 w ⊗ₘ ((lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) ⊗ₘ 𝟙 T))) ≫ ((𝟙 Z ⊗ₘ (assocInv w (z₁ ⊗ (z₂ ⊗ r)) T)) ≫ ((assocInv Z (w ⊗ (z₁ ⊗ (z₂ ⊗ r))) T) ≫ (((braid Z (w ⊗ (z₁ ⊗ (z₂ ⊗ r)))) ⊗ₘ 𝟙 T) ≫ ((assoc (w ⊗ (z₁ ⊗ (z₂ ⊗ r))) Z T) ≫ (assoc w (z₁ ⊗ (z₂ ⊗ r)) (Z ⊗ T)))))) ≅
      ((𝟙 Z ⊗ₘ (assocInv w r T)) ≫ ((assocInv Z (w ⊗ r) T) ≫ (((braid Z (w ⊗ r)) ⊗ₘ 𝟙 T) ≫ ((assoc (w ⊗ r) Z T) ≫ (assoc w r (Z ⊗ T)))))) ≫ (𝟙 w ⊗ₘ ((lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T))) :=
  Word.transport (lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r)
    (Word.comp (Word.whiskerL (Obj.atom (some Z)) (Word.assocInv (Obj.atom (some w)) (Obj.atom (none : Option B)) (Obj.atom (some T)))) (Word.comp (Word.assocInv (Obj.atom (some Z)) (Obj.tensor (Obj.atom (some w)) (Obj.atom (none : Option B))) (Obj.atom (some T))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (some Z)) (Obj.tensor (Obj.atom (some w)) (Obj.atom (none : Option B)))) (Obj.atom (some T))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom (some w)) (Obj.atom (none : Option B))) (Obj.atom (some Z)) (Obj.atom (some T))) (Word.assoc (Obj.atom (some w)) (Obj.atom (none : Option B)) (Obj.tensor (Obj.atom (some Z)) (Obj.atom (some T))))))))

/-- The bookkeeping of `srcAcrossCrossAbove`. -/
noncomputable def srcAcrossCrossAboveRebr (Z w z₁ z₂ r T : B) :
    ((𝟙 Z ⊗ₘ (𝟙 w ⊗ₘ ((𝟙 z₁ ⊗ₘ (assocInv z₂ r T)) ≫ (assocInv z₁ (z₂ ⊗ r) T)))) ≫ (((𝟙 Z ⊗ₘ (assocInv w (z₁ ⊗ (z₂ ⊗ r)) T)) ≫ ((assocInv Z (w ⊗ (z₁ ⊗ (z₂ ⊗ r))) T) ≫ (((braid Z (w ⊗ (z₁ ⊗ (z₂ ⊗ r)))) ⊗ₘ 𝟙 T) ≫ ((assoc (w ⊗ (z₁ ⊗ (z₂ ⊗ r))) Z T) ≫ (assoc w (z₁ ⊗ (z₂ ⊗ r)) (Z ⊗ T)))))) ≫ (𝟙 w ⊗ₘ ((assoc z₁ (z₂ ⊗ r) (Z ⊗ T)) ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ r (Z ⊗ T))))))) ≅
      ((((𝟙 Z ⊗ₘ ((𝟙 w ⊗ₘ ((𝟙 z₁ ⊗ₘ (assocInv z₂ r T)) ≫ (assocInv z₁ (z₂ ⊗ r) T))) ≫ (assocInv w (z₁ ⊗ (z₂ ⊗ r)) T))) ≫ (assocInv Z (w ⊗ (z₁ ⊗ (z₂ ⊗ r))) T)) ≫ ((braid Z (w ⊗ (z₁ ⊗ (z₂ ⊗ r)))) ⊗ₘ 𝟙 T)) ≫ ((assoc (w ⊗ (z₁ ⊗ (z₂ ⊗ r))) Z T) ≫ ((assoc w (z₁ ⊗ (z₂ ⊗ r)) (Z ⊗ T)) ≫ (𝟙 w ⊗ₘ ((assoc z₁ (z₂ ⊗ r) (Z ⊗ T)) ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ r (Z ⊗ T)))))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom Z) (Word.whiskerL (Obj.atom w) (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.assocInv (Obj.atom z₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)) (Obj.atom T))))) (Word.comp (Word.comp (Word.whiskerL (Obj.atom Z) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r))) (Obj.atom T))) (Word.comp (Word.assocInv (Obj.atom Z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)))) (Obj.atom T)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom Z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r))))) (Obj.atom T)) (Word.comp (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)))) (Obj.atom Z) (Obj.atom T)) (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r))) (Obj.tensor (Obj.atom Z) (Obj.atom T))))))) (Word.whiskerL (Obj.atom w) (Word.comp (Word.assoc (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)) (Obj.tensor (Obj.atom Z) (Obj.atom T))) (Word.whiskerL (Obj.atom z₁) (Word.assoc (Obj.atom z₂) (Obj.atom r) (Obj.tensor (Obj.atom Z) (Obj.atom T))))))))
    (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom Z) (Word.comp (Word.whiskerL (Obj.atom w) (Word.comp (Word.whiskerL (Obj.atom z₁) (Word.assocInv (Obj.atom z₂) (Obj.atom r) (Obj.atom T))) (Word.assocInv (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)) (Obj.atom T)))) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r))) (Obj.atom T)))) (Word.assocInv (Obj.atom Z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)))) (Obj.atom T))) (Word.whiskerR (Word.braid (Obj.atom Z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r))))) (Obj.atom T))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)))) (Obj.atom Z) (Obj.atom T)) (Word.comp (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r))) (Obj.tensor (Obj.atom Z) (Obj.atom T))) (Word.whiskerL (Obj.atom w) (Word.comp (Word.assoc (Obj.atom z₁) (Obj.tensor (Obj.atom z₂) (Obj.atom r)) (Obj.tensor (Obj.atom Z) (Obj.atom T))) (Word.whiskerL (Obj.atom z₁) (Word.assoc (Obj.atom z₂) (Obj.atom r) (Obj.tensor (Obj.atom Z) (Obj.atom T)))))))))

/-- **A source in the middle of the braided bundle, across the crossing** (kind `above`): the source on `(z₁, z₂)` inserted between the
strands `w` and `r` of `W = (w r)` after the crossing `⟦Z ▷ (w r)⟧` fires before the crossing `⟦Z ▷ (w z₁ z₂ r)⟧` instead. -/
noncomputable def srcAcrossCrossAbove {z₁ z₂ : B} (Z w : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (r T : B) :
    ((((𝟙 Z ⊗ₘ (assocInv w r T)) ≫ (assocInv Z (w ⊗ r) T)) ≫ ((braid Z (w ⊗ r)) ⊗ₘ 𝟙 T)) ≫ ((assoc (w ⊗ r) Z T) ≫ (assoc w r (Z ⊗ T)))) ≫ (𝟙 w ⊗ₘ (lunitInv (r ⊗ (Z ⊗ T)) ≫ (S ⊗ₘ 𝟙 (r ⊗ (Z ⊗ T))) ≫ assoc z₁ z₂ (r ⊗ (Z ⊗ T)))) ≅
      (𝟙 Z ⊗ₘ (𝟙 w ⊗ₘ (lunitInv (r ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ T)))) ≫ ((((𝟙 Z ⊗ₘ ((𝟙 w ⊗ₘ ((𝟙 z₁ ⊗ₘ (assocInv z₂ r T)) ≫ (assocInv z₁ (z₂ ⊗ r) T))) ≫ (assocInv w (z₁ ⊗ (z₂ ⊗ r)) T))) ≫ (assocInv Z (w ⊗ (z₁ ⊗ (z₂ ⊗ r))) T)) ≫ ((braid Z (w ⊗ (z₁ ⊗ (z₂ ⊗ r)))) ⊗ₘ 𝟙 T)) ≫ ((assoc (w ⊗ (z₁ ⊗ (z₂ ⊗ r))) Z T) ≫ ((assoc w (z₁ ⊗ (z₂ ⊗ r)) (Z ⊗ T)) ≫ (𝟙 w ⊗ₘ ((assoc z₁ (z₂ ⊗ r) (Z ⊗ T)) ≫ (𝟙 z₁ ⊗ₘ (assoc z₂ r (Z ⊗ T)))))))) :=
  whiskerLeftIso ((((𝟙 Z ⊗ₘ (assocInv w r T)) ≫ (assocInv Z (w ⊗ r) T)) ≫ ((braid Z (w ⊗ r)) ⊗ₘ 𝟙 T)) ≫ ((assoc (w ⊗ r) Z T) ≫ (assoc w r (Z ⊗ T))))
      (tlWhisk w (srcRegroup S r (Z ⊗ T) ≪≫ whiskerRightIso (tensorIdRight (lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) Z T).symm (assoc z₁ (z₂ ⊗ r) (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ T)))) ≪≫
        (tensorLeftComp w ((lunitInv r ≫ (S ⊗ₘ 𝟙 r) ≫ assoc z₁ z₂ r) ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) (assoc z₁ (z₂ ⊗ r) (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ T)))).symm) ≪⊗≫
    whiskerRightIso (srcAcrossCrossAboveTr Z w S r T).symm (𝟙 w ⊗ₘ (assoc z₁ (z₂ ⊗ r) (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ T)))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (tlWhisk Z (tlWhisk w (srcUnregroup S r T) ≪≫
          (tensorLeftComp w (lunitInv (r ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ T)) ((𝟙 z₁ ⊗ₘ assocInv z₂ r T) ≫ assocInv z₁ (z₂ ⊗ r) T)).symm) ≪≫
        (tensorLeftComp Z (𝟙 w ⊗ₘ (lunitInv (r ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ T))) (𝟙 w ⊗ₘ ((𝟙 z₁ ⊗ₘ assocInv z₂ r T) ≫ assocInv z₁ (z₂ ⊗ r) T))).symm) ((𝟙 Z ⊗ₘ (assocInv w (z₁ ⊗ (z₂ ⊗ r)) T)) ≫ ((assocInv Z (w ⊗ (z₁ ⊗ (z₂ ⊗ r))) T) ≫ (((braid Z (w ⊗ (z₁ ⊗ (z₂ ⊗ r)))) ⊗ₘ 𝟙 T) ≫ ((assoc (w ⊗ (z₁ ⊗ (z₂ ⊗ r))) Z T) ≫ (assoc w (z₁ ⊗ (z₂ ⊗ r)) (Z ⊗ T))))))) (𝟙 w ⊗ₘ (assoc z₁ (z₂ ⊗ r) (Z ⊗ T) ≫ (𝟙 z₁ ⊗ₘ assoc z₂ r (Z ⊗ T)))) ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ (𝟙 w ⊗ₘ (lunitInv (r ⊗ T) ≫ (S ⊗ₘ 𝟙 (r ⊗ T)) ≫ assoc z₁ z₂ (r ⊗ T)))) (srcAcrossCrossAboveRebr Z w z₁ z₂ r T) ≪⊗≫ Iso.refl _

/-- The pseudonaturality of `⟦Z ▷ w⟧`, rest `T`, in the 1-cell on the strand `w`: the top source `R•_w ⊙ (U_w ⊗ S) : w → w ⊗ (z₁ ⊗ z₂)`
(`Word.transport`). -/
noncomputable def srcAcrossCrossTopTr {z₁ z₂ : B} (Z w : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (T : B) :
    (𝟙 Z ⊗ₘ ((runitInv w ≫ (𝟙 w ⊗ₘ S)) ⊗ₘ 𝟙 T)) ≫ ((assocInv Z (w ⊗ (z₁ ⊗ z₂)) T) ≫ (((braid Z (w ⊗ (z₁ ⊗ z₂))) ⊗ₘ 𝟙 T) ≫ (assoc (w ⊗ (z₁ ⊗ z₂)) Z T))) ≅
      ((assocInv Z w T) ≫ (((braid Z w) ⊗ₘ 𝟙 T) ≫ (assoc w Z T))) ≫ ((runitInv w ≫ (𝟙 w ⊗ₘ S)) ⊗ₘ (𝟙 Z ⊗ₘ 𝟙 T)) :=
  Word.transport (runitInv w ≫ (𝟙 w ⊗ₘ S))
    (Word.comp (Word.assocInv (Obj.atom (some Z)) (Obj.atom (none : Option B)) (Obj.atom (some T))) (Word.comp (Word.whiskerR (Word.braid (Obj.atom (some Z)) (Obj.atom (none : Option B))) (Obj.atom (some T))) (Word.assoc (Obj.atom (none : Option B)) (Obj.atom (some Z)) (Obj.atom (some T)))))

/-- The bookkeeping of `srcAcrossCrossTop`. -/
noncomputable def srcAcrossCrossTopRebr (Z w z₁ z₂ T : B) :
    ((𝟙 Z ⊗ₘ ((𝟙 w ⊗ₘ (assocInv z₁ z₂ T)) ≫ (assocInv w (z₁ ⊗ z₂) T))) ≫ (((assocInv Z (w ⊗ (z₁ ⊗ z₂)) T) ≫ (((braid Z (w ⊗ (z₁ ⊗ z₂))) ⊗ₘ 𝟙 T) ≫ (assoc (w ⊗ (z₁ ⊗ z₂)) Z T))) ≫ ((assoc w (z₁ ⊗ z₂) (Z ⊗ T)) ≫ (𝟙 w ⊗ₘ (assoc z₁ z₂ (Z ⊗ T)))))) ≅
      ((((𝟙 Z ⊗ₘ ((𝟙 w ⊗ₘ (assocInv z₁ z₂ T)) ≫ (assocInv w (z₁ ⊗ z₂) T))) ≫ (assocInv Z (w ⊗ (z₁ ⊗ z₂)) T)) ≫ ((braid Z (w ⊗ (z₁ ⊗ z₂))) ⊗ₘ 𝟙 T)) ≫ ((assoc (w ⊗ (z₁ ⊗ z₂)) Z T) ≫ ((assoc w (z₁ ⊗ z₂) (Z ⊗ T)) ≫ (𝟙 w ⊗ₘ (assoc z₁ z₂ (Z ⊗ T)))))) :=
  rebr (Word.comp (Word.whiskerL (Obj.atom Z) (Word.comp (Word.whiskerL (Obj.atom w) (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T))) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.atom T)))) (Word.comp (Word.comp (Word.assocInv (Obj.atom Z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂))) (Obj.atom T)) (Word.comp (Word.whiskerR (Word.braid (Obj.atom Z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)))) (Obj.atom T)) (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂))) (Obj.atom Z) (Obj.atom T)))) (Word.comp (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.tensor (Obj.atom Z) (Obj.atom T))) (Word.whiskerL (Obj.atom w) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (Obj.tensor (Obj.atom Z) (Obj.atom T)))))))
    (Word.comp (Word.comp (Word.comp (Word.whiskerL (Obj.atom Z) (Word.comp (Word.whiskerL (Obj.atom w) (Word.assocInv (Obj.atom z₁) (Obj.atom z₂) (Obj.atom T))) (Word.assocInv (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.atom T)))) (Word.assocInv (Obj.atom Z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂))) (Obj.atom T))) (Word.whiskerR (Word.braid (Obj.atom Z) (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)))) (Obj.atom T))) (Word.comp (Word.assoc (Obj.tensor (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂))) (Obj.atom Z) (Obj.atom T)) (Word.comp (Word.assoc (Obj.atom w) (Obj.tensor (Obj.atom z₁) (Obj.atom z₂)) (Obj.tensor (Obj.atom Z) (Obj.atom T))) (Word.whiskerL (Obj.atom w) (Word.assoc (Obj.atom z₁) (Obj.atom z₂) (Obj.tensor (Obj.atom Z) (Obj.atom T)))))))

/-- **A source at the top of the braided bundle, across the crossing** (kind `top`; the shape of the landed `srcAcrossWg` with a
one-object `Z`): the source on `(z₁, z₂)` inserted above the strand `w` of `W = (w)` after the crossing `⟦Z ▷ w⟧` (rest `T`) fires before
the crossing `⟦Z ▷ (w z₁ z₂)⟧` instead (`srcRegroupR`, `Word.transport`, `srcRegroupRInv`, the bookkeeping `rebr`). -/
noncomputable def srcAcrossCrossTop {z₁ z₂ : B} (Z w : B) (S : unitObj B ⟶ z₁ ⊗ z₂) (T : B) :
    (((assocInv Z w T) ≫ ((braid Z w) ⊗ₘ 𝟙 T)) ≫ (assoc w Z T)) ≫ (𝟙 w ⊗ₘ (lunitInv (Z ⊗ T) ≫ (S ⊗ₘ 𝟙 (Z ⊗ T)) ≫ assoc z₁ z₂ (Z ⊗ T))) ≅
      (𝟙 Z ⊗ₘ (𝟙 w ⊗ₘ (lunitInv T ≫ (S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T))) ≫ ((((𝟙 Z ⊗ₘ ((𝟙 w ⊗ₘ (assocInv z₁ z₂ T)) ≫ (assocInv w (z₁ ⊗ z₂) T))) ≫ (assocInv Z (w ⊗ (z₁ ⊗ z₂)) T)) ≫ ((braid Z (w ⊗ (z₁ ⊗ z₂))) ⊗ₘ 𝟙 T)) ≫ ((assoc (w ⊗ (z₁ ⊗ z₂)) Z T) ≫ ((assoc w (z₁ ⊗ z₂) (Z ⊗ T)) ≫ (𝟙 w ⊗ₘ (assoc z₁ z₂ (Z ⊗ T)))))) :=
  whiskerLeftIso (((assocInv Z w T) ≫ ((braid Z w) ⊗ₘ 𝟙 T)) ≫ (assoc w Z T))
      (srcRegroupR S w (Z ⊗ T) ≪≫ whiskerRightIso (tensorIdRight (runitInv w ≫ (𝟙 w ⊗ₘ S)) Z T).symm (assoc w (z₁ ⊗ z₂) (Z ⊗ T) ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ (Z ⊗ T)))) ≪⊗≫
    whiskerRightIso (srcAcrossCrossTopTr Z w S T).symm (assoc w (z₁ ⊗ z₂) (Z ⊗ T) ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ (Z ⊗ T))) ≪⊗≫
    whiskerRightIso (whiskerRightIso (tlWhisk Z (srcRegroupRInv S w T) ≪≫
        (tensorLeftComp Z (𝟙 w ⊗ₘ (lunitInv T ≫ (S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T)) ((𝟙 w ⊗ₘ assocInv z₁ z₂ T) ≫ assocInv w (z₁ ⊗ z₂) T)).symm) ((assocInv Z (w ⊗ (z₁ ⊗ z₂)) T) ≫ (((braid Z (w ⊗ (z₁ ⊗ z₂))) ⊗ₘ 𝟙 T) ≫ (assoc (w ⊗ (z₁ ⊗ z₂)) Z T)))) (assoc w (z₁ ⊗ z₂) (Z ⊗ T) ≫ (𝟙 w ⊗ₘ assoc z₁ z₂ (Z ⊗ T))) ≪⊗≫
    whiskerLeftIso (𝟙 Z ⊗ₘ (𝟙 w ⊗ₘ (lunitInv T ≫ (S ⊗ₘ 𝟙 T) ≫ assoc z₁ z₂ T))) (srcAcrossCrossTopRebr Z w z₁ z₂ T) ≪⊗≫ Iso.refl _

end BraidedMonoidalBicategory

end Cattrace
