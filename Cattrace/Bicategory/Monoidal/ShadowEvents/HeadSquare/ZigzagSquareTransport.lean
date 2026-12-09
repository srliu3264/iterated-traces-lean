import Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.ZigzagSquareSplit
import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1
import Cattrace.Bicategory.Monoidal.NecklaceMoves
import Cattrace.Bicategory.Monoidal.Weak.Basic
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.TransportSquare

/-!
# Two flat chains of 2-isomorphisms and their transport under `− ⊗ U_W`

Two definitions and eight theorems, proved, no `sorry` (proved by SHEAF G3 hand TT for G4, 2026-12-02). Arbitrary 1-cells of a weak
monoidal bicategory: no braiding, no event. The two chains are the shapes, before `− ⊗ U_W`, of the two sides of the zigzag square
`ShadowEventsUpper.HeadZigzagSquare` of the head square (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.Cut`);
`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquare` instantiates them. `U_W` is the identity 1-cell of `W`,
`trWhisk e W` is the 2-isomorphism `e` under `− ⊗ U_W`, `trSplit` is the split of a composite of
`Cattrace.Bicategory.Monoidal.ShadowEvents.HeadSquare.ZigzagSquareSplit`, and `Transports` is the transport square of
`Cattrace.Bicategory.TransportSquare`.

* `headZigzagLowPush k9 k10 k11 : (q ≫ (c ≫ (a ≫ (d ≫ r)))) ≫ N ≅ q ≫ (c ≫ (n₁ ≫ (a' ≫ (d' ≫ r'))))`, for squares `k9 : r ≫ N ≅ NI ≫ r'`,
  `k10 : d ≫ NI ≅ ND ≫ d'`, `k11 : a ≫ ND ≅ n₁ ≫ a'` — a 1-cell `N` behind a five-letter word is carried in front of the last three letters,
  one square at a time. Eleven cells, each written: the three squares, whiskered, and eight associators.
* `headZigzagUpChain θ z t : p ≫ (s ≫ (u₁ ≫ (u₂ ≫ u₃))) ≅ q ≫ (ch ≫ (n₁ ≫ (a ≫ (d ≫ r))))`, for `θ : u₁ ≫ (u₂ ≫ u₃) ≅ b₁ ≫ (b₂ ≫ (a ≫ (d ≫ r)))`,
  `z : p ≫ (s ≫ b₁) ≅ q ≫ c₁`, `t : c₁ ≫ b₂ ≅ ch ≫ n₁` — a five-letter word rewritten by a cell of its last three letters, a cell of its
  first two letters with the first new one, and a square. Eight cells, each written: the three cells, whiskered, and five associators.
* `headZigzagLowPush_transports`, `headZigzagUpChain_transports` — each chain under `− ⊗ U_W`, followed by the split of its target
  word into letters, equals the split of its source word followed by the chain of its three cells between their tensorators, glued
  by bicategorical coherence (`⊗≫`). The splits are the trees of `trSplit` along the bracketings, `Iso.refl` at the letters. The
  cells between the tensorators: for a square `k : u₁ ≫ u₂ ≅ v₁ ≫ v₂`, `tensorRightComp u₁ u₂ W ≪≫ trWhisk k W ≪≫ (tensorRightComp v₁ v₂ W).symm`;
  for `θ`, `tensorRightComp₃ u₁ u₂ u₃ W ≪≫ trWhisk θ W` followed by the nested inverse tensorators of its five-letter target; for `z`,
  an associator, `tensorRightComp s b₁ W` behind `p ⊗ U_W`, `tensorRightComp p (s ≫ b₁) W`, `trWhisk z W`, `(tensorRightComp q c₁ W).symm`.
* The rules of the transports: `trSplit_transports_whiskerLeftIso`, `trSplit_transports_whiskerRightIso`,
  `trSplit_transports_associator_symm` (the rules of the split module, read for isomorphisms), `trSplit_transports_square` (a square of
  two letters into two), `trSplit_transports_sinkHalf` (a cell of three letters into five), `trSplit_transports_srcSlide` (a cell of three
  letters into two, up to the associator of the three split letters).

**The class and the namespace.** Everything is typed over `MonoidalBicategoryWeak`, and the theorems bind it; the namespace is
`Cattrace.MonoidalBicategory`.

**Proof.** `trWhisk_trans_weak` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.BrickTransportR1`) turns a chain under
`− ⊗ U_W` into the composite of its cells under `− ⊗ U_W`; each cell is transported by one of the rules above, and the squares are
composed by `Transports.comp` (`Cattrace.Bicategory.TransportSquare`); the composite of the transported cells is the `⊗≫` chain by
bicategorical coherence (the tactic `bicategory`). The three rules for single cells hold by unfolding `trSplit` and cancelling the
tensorators.

**Source.** No document states them; they are bookkeeping for the pseudofunctor `− ⊗ U_W`, separated from the braided structure so that
each step elaborates on letters.

**The consumer.** `ShadowEventsUpper.headZigzagSquare` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.HeadSquare.ZigzagSquare`). There
`W` is the dual 0-cell of the events at `R`; `k9`, `k10`, `k11` are the 2-isomorphisms that the cells `ShadowEvents.k9`, `ShadowEvents.k10`,
`ShadowEvents.k11` of the lower opening hold between their tensorators; `θ` is `Cattrace.ZigzagBraided.zbMidSnkGen`, `z` is `Cattrace.ZigzagBraided.zbSrcSnk`, and `t` is the
2-isomorphism that `ShadowEventsUpper.headThetaN` holds between its outer tensorators. The transported cells of `θ` and `z` are then
the cells `ShadowEventsUpper.sinkHalfSnkUnder` and `BraidedMonoidalBicategory.sourcePassSrcSnk` of the head square, which is why two
of the rules carry the words `sinkHalf` and `srcSlide` in their names.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace

namespace MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategoryWeak B] {W : B}

section Rules

variable {X Y Z : B}

/-- `trSplit_transports_whiskerLeft` for an isomorphism. -/
theorem trSplit_transports_whiskerLeftIso {f : X ⟶ Y} {g g₂ : Y ⟶ Z} {f' : X ⊗ W ⟶ Y ⊗ W} {g' g₂' : Y ⊗ W ⟶ Z ⊗ W}
    (ef : f ⊗ₘ 𝟙 W ≅ f') {eg : g ⊗ₘ 𝟙 W ≅ g'} {eg₂ : g₂ ⊗ₘ 𝟙 W ≅ g₂'} {θ : g ≅ g₂} {ζ : g' ⟶ g₂'}
    (h : Transports eg eg₂ (trWhisk θ W).hom ζ) :
    Transports (trSplit W ef eg) (trSplit W ef eg₂) (trWhisk (whiskerLeftIso f θ) W).hom (f' ◁ ζ) :=
  trSplit_transports_whiskerLeft ef h

/-- `trSplit_transports_whiskerRight` for an isomorphism. -/
theorem trSplit_transports_whiskerRightIso {f f₂ : X ⟶ Y} {g : Y ⟶ Z} {f' f₂' : X ⊗ W ⟶ Y ⊗ W} {g' : Y ⊗ W ⟶ Z ⊗ W}
    {ef : f ⊗ₘ 𝟙 W ≅ f'} {ef₂ : f₂ ⊗ₘ 𝟙 W ≅ f₂'} {θ : f ≅ f₂} {ζ : f' ⟶ f₂'}
    (h : Transports ef ef₂ (trWhisk θ W).hom ζ) (eg : g ⊗ₘ 𝟙 W ≅ g') :
    Transports (trSplit W ef eg) (trSplit W ef₂ eg) (trWhisk (whiskerRightIso θ g) W).hom (ζ ▷ g') :=
  trSplit_transports_whiskerRight h eg

/-- `trSplit_transports_associator_inv` with the inverse associator as an isomorphism. -/
theorem trSplit_transports_associator_symm {V : B} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V} {f' : X ⊗ W ⟶ Y ⊗ W}
    {g' : Y ⊗ W ⟶ Z ⊗ W} {h' : Z ⊗ W ⟶ V ⊗ W} (ef : f ⊗ₘ 𝟙 W ≅ f') (eg : g ⊗ₘ 𝟙 W ≅ g') (eh : h ⊗ₘ 𝟙 W ≅ h') :
    Transports (trSplit W ef (trSplit W eg eh)) (trSplit W (trSplit W ef eg) eh)
      (trWhisk (α_ f g h).symm W).hom (α_ f' g' h').inv :=
  trSplit_transports_associator_inv ef eg eh

/-- A square of two letters into two is transported, between the splits of its sides, to the square between the tensorators. -/
theorem trSplit_transports_square {Z' : B} {u₁ : X ⟶ Y} {u₂ : Y ⟶ Z} {v₁ : X ⟶ Z'} {v₂ : Z' ⟶ Z} (k : u₁ ≫ u₂ ≅ v₁ ≫ v₂) :
    Transports (trSplit W (Iso.refl (u₁ ⊗ₘ 𝟙 W)) (Iso.refl (u₂ ⊗ₘ 𝟙 W)))
      (trSplit W (Iso.refl (v₁ ⊗ₘ 𝟙 W)) (Iso.refl (v₂ ⊗ₘ 𝟙 W))) (trWhisk k W).hom
      (tensorRightComp u₁ u₂ W ≪≫ trWhisk k W ≪≫ (tensorRightComp v₁ v₂ W).symm).hom := by
  unfold Transports trSplit
  simp

end Rules

section LowPush

variable {X₁ X₂ X₃ X₄ X₅ X₆ X₇ Y₄ Y₅ Y₆ : B} {q : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {a : X₃ ⟶ X₄} {d : X₄ ⟶ X₅} {r : X₅ ⟶ X₆}
  {N : X₆ ⟶ X₇} {NI : X₅ ⟶ Y₆} {r' : Y₆ ⟶ X₇} {ND : X₄ ⟶ Y₅} {d' : Y₅ ⟶ Y₆} {n₁ : X₃ ⟶ Y₄} {a' : Y₄ ⟶ Y₅}
  (k9 : r ≫ N ≅ NI ≫ r') (k10 : d ≫ NI ≅ ND ≫ d') (k11 : a ≫ ND ≅ n₁ ≫ a')

/-- A 1-cell `N` behind the word `q (c (a (d r)))` carried in front of its last three letters by the squares `k9`, `k10`, `k11`:
eleven cells, every associator written. -/
def headZigzagLowPush : (q ≫ (c ≫ (a ≫ (d ≫ r)))) ≫ N ≅ q ≫ (c ≫ (n₁ ≫ (a' ≫ (d' ≫ r')))) :=
  α_ q (c ≫ (a ≫ (d ≫ r))) N ≪≫
    whiskerLeftIso q (α_ c (a ≫ (d ≫ r)) N) ≪≫
    whiskerLeftIso q (whiskerLeftIso c (α_ a (d ≫ r) N)) ≪≫
    whiskerLeftIso q (whiskerLeftIso c (whiskerLeftIso a (α_ d r N))) ≪≫
    whiskerLeftIso q (whiskerLeftIso c (whiskerLeftIso a (whiskerLeftIso d k9))) ≪≫
    whiskerLeftIso q (whiskerLeftIso c (whiskerLeftIso a (α_ d NI r').symm)) ≪≫
    whiskerLeftIso q (whiskerLeftIso c (whiskerLeftIso a (whiskerRightIso k10 r'))) ≪≫
    whiskerLeftIso q (whiskerLeftIso c (whiskerLeftIso a (α_ ND d' r'))) ≪≫
    whiskerLeftIso q (whiskerLeftIso c (α_ a ND (d' ≫ r')).symm) ≪≫
    whiskerLeftIso q (whiskerLeftIso c (whiskerRightIso k11 (d' ≫ r'))) ≪≫
    whiskerLeftIso q (whiskerLeftIso c (α_ n₁ a' (d' ≫ r')))

/-- **The transport of `headZigzagLowPush` under `− ⊗ U_W`**: between the splits of its two words it is the chain of the three
squares between their tensorators. -/
theorem headZigzagLowPush_transports :
    (trWhisk (headZigzagLowPush (q := q) (c := c) k9 k10 k11) W).hom ≫
        (trSplit W (Iso.refl (q ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (c ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (n₁ ⊗ₘ 𝟙 W))
          (trSplit W (Iso.refl (a' ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (d' ⊗ₘ 𝟙 W)) (Iso.refl (r' ⊗ₘ 𝟙 W))))))).hom =
      (trSplit W (trSplit W (Iso.refl (q ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (c ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (a ⊗ₘ 𝟙 W))
          (trSplit W (Iso.refl (d ⊗ₘ 𝟙 W)) (Iso.refl (r ⊗ₘ 𝟙 W)))))) (Iso.refl (N ⊗ₘ 𝟙 W))).hom ≫
        (𝟙 (((q ⊗ₘ 𝟙 W) ≫ (c ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (d ⊗ₘ 𝟙 W) ≫ (r ⊗ₘ 𝟙 W)) ≫ (N ⊗ₘ 𝟙 W)) ⊗≫
          ((q ⊗ₘ 𝟙 W) ≫ (c ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (d ⊗ₘ 𝟙 W)) ◁
            (tensorRightComp r N W ≪≫ trWhisk k9 W ≪≫ (tensorRightComp NI r' W).symm).hom ⊗≫
          ((q ⊗ₘ 𝟙 W) ≫ (c ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W)) ◁
            (tensorRightComp d NI W ≪≫ trWhisk k10 W ≪≫ (tensorRightComp ND d' W).symm).hom ▷ (r' ⊗ₘ 𝟙 W) ⊗≫
          ((q ⊗ₘ 𝟙 W) ≫ (c ⊗ₘ 𝟙 W)) ◁
            (tensorRightComp a ND W ≪≫ trWhisk k11 W ≪≫ (tensorRightComp n₁ a' W).symm).hom ▷
              ((d' ⊗ₘ 𝟙 W) ≫ (r' ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 ((q ⊗ₘ 𝟙 W) ≫ (c ⊗ₘ 𝟙 W) ≫ (n₁ ⊗ₘ 𝟙 W) ≫ (a' ⊗ₘ 𝟙 W) ≫ (d' ⊗ₘ 𝟙 W) ≫ (r' ⊗ₘ 𝟙 W))) := by
  unfold headZigzagLowPush
  simp only [trWhisk_trans_weak, Iso.trans_hom]
  refine (Transports.eq
    ((trSplit_transports_associator _ _ _).comp
    ((trSplit_transports_whiskerLeftIso _ (trSplit_transports_associator _ _ _)).comp
    ((trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _
      (trSplit_transports_associator _ _ _))).comp
    ((trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _
      (trSplit_transports_associator _ _ _)))).comp
    ((trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _
      (trSplit_transports_whiskerLeftIso _ (trSplit_transports_square k9))))).comp
    ((trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _
      (trSplit_transports_associator_symm _ _ _)))).comp
    ((trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _
      (trSplit_transports_whiskerRightIso (trSplit_transports_square k10) _)))).comp
    ((trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _
      (trSplit_transports_associator _ _ _)))).comp
    ((trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _
      (trSplit_transports_associator_symm _ _ _))).comp
    ((trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _
      (trSplit_transports_whiskerRightIso (trSplit_transports_square k11) _))).comp
    (trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _
      (trSplit_transports_associator _ _ _)))))))))))))).trans ?_
  refine whisker_eq _ ?_
  simp only [Iso.trans_hom, Iso.symm_hom]
  bicategory

end LowPush

section UpChain

variable {X₁ X₂ X₃ X₄ X₅ X₆ Z₁ Z₂ Z₃ Z₄ Q₁ Q₂ : B} {p : X₁ ⟶ X₂} {s : X₂ ⟶ X₃} {u₁ : X₃ ⟶ X₄} {u₂ : X₄ ⟶ X₅}
  {u₃ : X₅ ⟶ X₆} {b₁ : X₃ ⟶ Z₁} {b₂ : Z₁ ⟶ Z₂} {a : Z₂ ⟶ Z₃} {d : Z₃ ⟶ Z₄} {r : Z₄ ⟶ X₆} {q : X₁ ⟶ Q₁} {c₁ : Q₁ ⟶ Z₁}
  {ch : Q₁ ⟶ Q₂} {n₁ : Q₂ ⟶ Z₂}

/-- A cell of three letters into five, between the tensorators of its two words (the form of `sinkHalfSnkUnder`), is the
transport of the cell between the splits of the two words. -/
theorem trSplit_transports_sinkHalf (θ : u₁ ≫ (u₂ ≫ u₃) ≅ b₁ ≫ (b₂ ≫ (a ≫ (d ≫ r)))) :
    Transports (trSplit W (Iso.refl (u₁ ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (u₂ ⊗ₘ 𝟙 W)) (Iso.refl (u₃ ⊗ₘ 𝟙 W))))
      (trSplit W (Iso.refl (b₁ ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (b₂ ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (a ⊗ₘ 𝟙 W))
        (trSplit W (Iso.refl (d ⊗ₘ 𝟙 W)) (Iso.refl (r ⊗ₘ 𝟙 W))))))
      (trWhisk θ W).hom
      (tensorRightComp₃ u₁ u₂ u₃ W ≪≫ trWhisk θ W ≪≫ (tensorRightComp b₁ (b₂ ≫ (a ≫ (d ≫ r))) W).symm ≪≫
        whiskerLeftIso (b₁ ⊗ₘ 𝟙 W) ((tensorRightComp b₂ (a ≫ (d ≫ r)) W).symm ≪≫
          whiskerLeftIso (b₂ ⊗ₘ 𝟙 W) (tensorRightComp₃ a d r W).symm)).hom := by
  unfold Transports trSplit tensorRightComp₃
  simp

/-- A cell of three letters into two, between the tensorators of its two words (the form of `sourcePassSrcSnk`), is the
transport of the cell between the splits of the two words, up to the associator of the three split letters. -/
theorem trSplit_transports_srcSlide (z : p ≫ (s ≫ b₁) ≅ q ≫ c₁) :
    Transports (trSplit W (Iso.refl (p ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (s ⊗ₘ 𝟙 W)) (Iso.refl (b₁ ⊗ₘ 𝟙 W))))
      (trSplit W (Iso.refl (q ⊗ₘ 𝟙 W)) (Iso.refl (c₁ ⊗ₘ 𝟙 W))) (trWhisk z W).hom
      ((α_ (p ⊗ₘ 𝟙 W) (s ⊗ₘ 𝟙 W) (b₁ ⊗ₘ 𝟙 W)).inv ≫
        (α_ (p ⊗ₘ 𝟙 W) (s ⊗ₘ 𝟙 W) (b₁ ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso (p ⊗ₘ 𝟙 W) (tensorRightComp s b₁ W) ≪≫
          tensorRightComp p (s ≫ b₁) W ≪≫ trWhisk z W ≪≫ (tensorRightComp q c₁ W).symm).hom) := by
  unfold Transports trSplit
  simp

variable (θ : u₁ ≫ (u₂ ≫ u₃) ≅ b₁ ≫ (b₂ ≫ (a ≫ (d ≫ r)))) (z : p ≫ (s ≫ b₁) ≅ q ≫ c₁) (t : c₁ ≫ b₂ ≅ ch ≫ n₁)

/-- The word `p (s (u₁ (u₂ u₃)))` rewritten by a cell `θ` of its last three letters, a cell `z` of `p`, `s` and the first new
letter, and a square `t`: eight cells, every associator written. -/
def headZigzagUpChain : p ≫ (s ≫ (u₁ ≫ (u₂ ≫ u₃))) ≅ q ≫ (ch ≫ (n₁ ≫ (a ≫ (d ≫ r)))) :=
  whiskerLeftIso p (whiskerLeftIso s θ) ≪≫
    whiskerLeftIso p (α_ s b₁ (b₂ ≫ (a ≫ (d ≫ r)))).symm ≪≫
    (α_ p (s ≫ b₁) (b₂ ≫ (a ≫ (d ≫ r)))).symm ≪≫
    whiskerRightIso z (b₂ ≫ (a ≫ (d ≫ r))) ≪≫
    α_ q c₁ (b₂ ≫ (a ≫ (d ≫ r))) ≪≫
    whiskerLeftIso q (α_ c₁ b₂ (a ≫ (d ≫ r))).symm ≪≫
    whiskerLeftIso q (whiskerRightIso t (a ≫ (d ≫ r))) ≪≫
    whiskerLeftIso q (α_ ch n₁ (a ≫ (d ≫ r)))

/-- **The transport of `headZigzagUpChain` under `− ⊗ U_W`**: between the splits of its two words it is the chain of the three
cells between their tensorators. -/
theorem headZigzagUpChain_transports :
    (trWhisk (headZigzagUpChain θ z t) W).hom ≫
        (trSplit W (Iso.refl (q ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (ch ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (n₁ ⊗ₘ 𝟙 W))
          (trSplit W (Iso.refl (a ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (d ⊗ₘ 𝟙 W)) (Iso.refl (r ⊗ₘ 𝟙 W))))))).hom =
      (trSplit W (Iso.refl (p ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (s ⊗ₘ 𝟙 W)) (trSplit W (Iso.refl (u₁ ⊗ₘ 𝟙 W))
          (trSplit W (Iso.refl (u₂ ⊗ₘ 𝟙 W)) (Iso.refl (u₃ ⊗ₘ 𝟙 W)))))).hom ≫
        (𝟙 ((p ⊗ₘ 𝟙 W) ≫ (s ⊗ₘ 𝟙 W) ≫ (u₁ ⊗ₘ 𝟙 W) ≫ (u₂ ⊗ₘ 𝟙 W) ≫ (u₃ ⊗ₘ 𝟙 W)) ⊗≫
          ((p ⊗ₘ 𝟙 W) ≫ (s ⊗ₘ 𝟙 W)) ◁
            (tensorRightComp₃ u₁ u₂ u₃ W ≪≫ trWhisk θ W ≪≫ (tensorRightComp b₁ (b₂ ≫ (a ≫ (d ≫ r))) W).symm ≪≫
              whiskerLeftIso (b₁ ⊗ₘ 𝟙 W) ((tensorRightComp b₂ (a ≫ (d ≫ r)) W).symm ≪≫
                whiskerLeftIso (b₂ ⊗ₘ 𝟙 W) (tensorRightComp₃ a d r W).symm)).hom ⊗≫
          (α_ (p ⊗ₘ 𝟙 W) (s ⊗ₘ 𝟙 W) (b₁ ⊗ₘ 𝟙 W) ≪≫ whiskerLeftIso (p ⊗ₘ 𝟙 W) (tensorRightComp s b₁ W) ≪≫
              tensorRightComp p (s ≫ b₁) W ≪≫ trWhisk z W ≪≫ (tensorRightComp q c₁ W).symm).hom ▷
            ((b₂ ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (d ⊗ₘ 𝟙 W) ≫ (r ⊗ₘ 𝟙 W)) ⊗≫
          (q ⊗ₘ 𝟙 W) ◁
            (tensorRightComp c₁ b₂ W ≪≫ trWhisk t W ≪≫ (tensorRightComp ch n₁ W).symm).hom ▷
              ((a ⊗ₘ 𝟙 W) ≫ (d ⊗ₘ 𝟙 W) ≫ (r ⊗ₘ 𝟙 W)) ⊗≫
          𝟙 ((q ⊗ₘ 𝟙 W) ≫ (ch ⊗ₘ 𝟙 W) ≫ (n₁ ⊗ₘ 𝟙 W) ≫ (a ⊗ₘ 𝟙 W) ≫ (d ⊗ₘ 𝟙 W) ≫ (r ⊗ₘ 𝟙 W))) := by
  unfold headZigzagUpChain
  simp only [trWhisk_trans_weak, Iso.trans_hom]
  refine (Transports.eq <|
    (trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerLeftIso _ (trSplit_transports_sinkHalf θ))).comp <|
    (trSplit_transports_whiskerLeftIso _ (trSplit_transports_associator_symm _ _ _)).comp <|
    (trSplit_transports_associator_symm _ _ _).comp <|
    (trSplit_transports_whiskerRightIso (trSplit_transports_srcSlide z) _).comp <|
    (trSplit_transports_associator _ _ _).comp <|
    (trSplit_transports_whiskerLeftIso _ (trSplit_transports_associator_symm _ _ _)).comp <|
    (trSplit_transports_whiskerLeftIso _ (trSplit_transports_whiskerRightIso (trSplit_transports_square t) _)).comp <|
    trSplit_transports_whiskerLeftIso _ (trSplit_transports_associator _ _ _)).trans ?_
  refine whisker_eq _ ?_
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  bicategory

end UpChain

end MonoidalBicategory

end Cattrace
