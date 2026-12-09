import Cattrace.Bicategory.Monoidal.SlotUnitForms.RightBricks
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Unnest
import Cattrace.Bicategory.Monoidal.SlotUnitForms.WalkNormal
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkUnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnitCarry
import Cattrace.Bicategory.Monoidal.SlotUnitForms.SinkCrossNat

/-!
# A box across the crossing of the right identity

The walk blocks of words 28 and 34 of `gamma1SlotR` (G4's `g1eRASq28Blk445`, `g1eRASq34Blk363`) move a box `N`, resp. `P`,
across the no-rest sink brick `sinkAcrossZ₀'` and its unmerged crossing. This part has the generic identities they need:

* `braidNat_sink_isModif_W`, `sinkAcrossZ₀'_isModif_W`: the brick is a modification in the second strand of the crossed
  bundle `W = W₁ ⊗ W₂` (a box `g : W₂ ⟶ W₂'` passes the sink-first word as it passes the crossing-first word);
* `strandObj`, `holeObj`, `crossJW`, `crossJW'`, `crossHexW`, `crossHW`, `crossBW`: the merged crossing word of the brick and its
  unmerging into `β2 ⊙ β3`, as coherence words with a hole at the strand `W₂`; `unmergeIso`: G4's `unmergeT` cell (two `rebr`
  bookkeeping cells around the hexagon `hexSVar₁`);
* `transport_unmerge_isModif`: the unmerging is a modification between the transports of a box on `W₂` along the merged and
  along the unmerged crossing (`rebr_transport`, `hexSVar₁_isModif`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

section Braided

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

open BraidedMonoidalBicategory

/-- The braid letter `b_{(sink, U_W)}` of the no-rest brick is natural in the crossed strand `W` (`IsModif.interchange`
of `b` at the square `(unit square of the sink, idNat t)`). -/
theorem braidNat_sink_isModif_W {y₁ y₂ Z W W' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (t : W ⟶ W') :
    IsModif
      (compNat (postNat (tensorFun B) (Iso.prod (λ_ (sinkAtF F Z) ≪≫ (ρ_ (sinkAtF F Z)).symm) (idNat t)))
        (braidNat (𝟙 Z) t))
      (compNat (braidNat (𝟙 (y₁ ⊗ (y₂ ⊗ Z))) t)
        (postNat (tensorFun B) (Iso.prod (idNat t) (λ_ (sinkAtF F Z) ≪≫ (ρ_ (sinkAtF F Z)).symm))))
      (braidNat (sinkAtF F Z) (𝟙 W')).hom (braidNat (sinkAtF F Z) (𝟙 W)).hom := by
  have h := IsModif.interchange (braidEquiv B).hom
    (Iso.prod (λ_ (sinkAtF F Z) ≪≫ (ρ_ (sinkAtF F Z)).symm) (idNat t) :
      (𝟙 (y₁ ⊗ (y₂ ⊗ Z)) ×ₘ t) ≫ (sinkAtF F Z ×ₘ 𝟙 W') ≅ (sinkAtF F Z ×ₘ 𝟙 W) ≫ (𝟙 Z ×ₘ t))
  rw [postNat_braidTarget] at h
  exact h

/-- **The no-rest Z-bundle sink brick is a modification in a strand of `W`.** Along `g : W₂ ⟶ W₂'` on the second strand of
the crossed bundle `W = W₁ ⊗ W₂`, the instances of `sinkAcrossZ₀'` satisfy the modification axiom from the transport of the
crossing-first word (`U ⊗ κ⁻`, `κ⁻`, `b_{(U, U ⊗ g)}`, `a_{(U, g, U)}`, the interchange of `g` with the sink under `U_{W₁}`)
to the transport of the sink-first word (the sink's carry past `U ⊗ (U ⊗ g)`, `b_{(U, U ⊗ g)}`, `a_{(U, g, U)}`). -/
theorem sinkAcrossZ₀'_isModif_W {y₁ y₂ Z W₁ W₂ W₂' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : W₂ ⟶ W₂') :
    IsModif
      (compNat (compNat (compNat (compNat
            (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ Z (𝟙 W₁ ⊗ₘ g)))
            (slotKappaInv y₁ (y₂ ⊗ Z) (𝟙 W₁ ⊗ₘ g)))
          (braidNat (𝟙 (y₁ ⊗ (y₂ ⊗ Z))) (𝟙 W₁ ⊗ₘ g)))
        (assocNat (𝟙 W₁) g (𝟙 (y₁ ⊗ (y₂ ⊗ Z)))))
        (whiskerNatLeft (𝟙 W₁) (blockInterchange g (sinkAtF F Z)).symm))
      (compNat (sinkBottomPast F (𝟙 Z ⊗ₘ (𝟙 W₁ ⊗ₘ g)))
        (compNat (braidNat (𝟙 Z) (𝟙 W₁ ⊗ₘ g)) (assocNat (𝟙 W₁) g (𝟙 Z))))
      (sinkAcrossZ₀' F Z W₁ W₂').hom (sinkAcrossZ₀' F Z W₁ W₂).hom := by
  have h₁ := sinkRegroup_isModif_rest F Z (𝟙 W₁ ⊗ₘ g)
  rw [blockInterchange_eq_postNat] at h₁
  have h₂ := braidNat_sink_isModif_W (y₁ := y₁) (y₂ := y₂) (Z := Z) F (𝟙 W₁ ⊗ₘ g)
  have h₃ := IsModif.interchange (assocEquiv B).hom
    (Iso.prod (idNat (𝟙 W₁)) (Iso.prod (idNat g) (λ_ (sinkAtF F Z) ≪≫ (ρ_ (sinkAtF F Z)).symm)) :
      (𝟙 W₁ ×ₘ (g ×ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ Z)))) ≫ (𝟙 W₁ ×ₘ (𝟙 W₂' ×ₘ sinkAtF F Z)) ≅
        (𝟙 W₁ ×ₘ (𝟙 W₂ ×ₘ sinkAtF F Z)) ≫ (𝟙 W₁ ×ₘ (g ×ₘ 𝟙 Z)))
  rw [postNat_assocSource, postNat_assocTarget] at h₃
  have h₄ := IsModif.map₂ (tensorFun B)
    ((IsModif.mapId (tensorFun B) (𝟙 W₁ ×ₘ g)).prod (IsModif.id (λ_ (sinkAtF F Z) ≪≫ (ρ_ (sinkAtF F Z)).symm)))
  rw [idNat_prod] at h₄
  unfold sinkAcrossZ₀' sinkAcrossZ₀
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, tensorIdLeft, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    blockInterchange_symm_eq_whiskerNatLeft]
  have S1 := IsModif.associator
    (compNat (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ Z (𝟙 W₁ ⊗ₘ g))) (slotKappaInv y₁ (y₂ ⊗ Z) (𝟙 W₁ ⊗ₘ g)))
      (braidNat (𝟙 (y₁ ⊗ (y₂ ⊗ Z))) (𝟙 W₁ ⊗ₘ g)))
    (assocNat (𝟙 W₁) g (𝟙 (y₁ ⊗ (y₂ ⊗ Z))))
    (whiskerNatLeft (𝟙 W₁) (whiskerNatLeft g (λ_ (sinkAtF F Z) ≪≫ (ρ_ (sinkAtF F Z)).symm)))
  have S2 := IsModif.whiskerLeft
    (compNat (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ Z (𝟙 W₁ ⊗ₘ g))) (slotKappaInv y₁ (y₂ ⊗ Z) (𝟙 W₁ ⊗ₘ g)))
      (braidNat (𝟙 (y₁ ⊗ (y₂ ⊗ Z))) (𝟙 W₁ ⊗ₘ g)))
    ((IsModif.symm h₃).comp (h₄.whiskerRight (assocNat (𝟙 W₁) g (𝟙 Z))))
  have S3 := IsModif.associator_inv
    (compNat (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ Z (𝟙 W₁ ⊗ₘ g))) (slotKappaInv y₁ (y₂ ⊗ Z) (𝟙 W₁ ⊗ₘ g)))
      (braidNat (𝟙 (y₁ ⊗ (y₂ ⊗ Z))) (𝟙 W₁ ⊗ₘ g)))
    (whiskerNatLeft (𝟙 W₁ ⊗ₘ g) (λ_ (sinkAtF F Z) ≪≫ (ρ_ (sinkAtF F Z)).symm)) (assocNat (𝟙 W₁) g (𝟙 Z))
  have S4 := IsModif.whiskerRight
    ((((IsModif.associator
        (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ Z (𝟙 W₁ ⊗ₘ g))) (slotKappaInv y₁ (y₂ ⊗ Z) (𝟙 W₁ ⊗ₘ g)))
        (braidNat (𝟙 (y₁ ⊗ (y₂ ⊗ Z))) (𝟙 W₁ ⊗ₘ g))
        (whiskerNatLeft (𝟙 W₁ ⊗ₘ g) (λ_ (sinkAtF F Z) ≪≫ (ρ_ (sinkAtF F Z)).symm))).comp
      (IsModif.whiskerLeft
        (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ Z (𝟙 W₁ ⊗ₘ g))) (slotKappaInv y₁ (y₂ ⊗ Z) (𝟙 W₁ ⊗ₘ g)))
        (IsModif.symm h₂))).comp
      (IsModif.associator_inv
        (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ Z (𝟙 W₁ ⊗ₘ g))) (slotKappaInv y₁ (y₂ ⊗ Z) (𝟙 W₁ ⊗ₘ g)))
        (whiskerNatRight (λ_ (sinkAtF F Z) ≪≫ (ρ_ (sinkAtF F Z)).symm) (𝟙 W₁ ⊗ₘ g)) (braidNat (𝟙 Z) (𝟙 W₁ ⊗ₘ g)))).comp
      ((IsModif.symm h₁).whiskerRight (braidNat (𝟙 Z) (𝟙 W₁ ⊗ₘ g)))) (assocNat (𝟙 W₁) g (𝟙 Z))
  have S5 := IsModif.associator (sinkBottomPast F (𝟙 Z ⊗ₘ (𝟙 W₁ ⊗ₘ g))) (braidNat (𝟙 Z) (𝟙 W₁ ⊗ₘ g))
    (assocNat (𝟙 W₁) g (𝟙 Z))
  exact S1.comp (S2.comp (S3.comp (S4.comp S5)))

/-! ### The merged crossing and its unmerging, as words with a hole at the second strand of `W`

G4's `unmergeT:s,jEb` cell re-brackets the four-letter crossing word of the brick (`crossJW`) into the two crossings
`β2 ⊙ β3` (`crossBW`) through the hexagon `hexSVar₁` (two `rebr` bookkeeping cells around it). -/

/-- The strand `X` of a word with a hole. -/
abbrev strandObj (X : B) : Obj (Option B) := Obj.atom (some X)

/-- The hole of a word with a hole. -/
abbrev holeObj : Obj (Option B) := Obj.atom none

/-- The four-letter crossing word `((U ⊗ a•) ⊙ a•) ⊙ b) ⊙ a` of the no-rest brick, the hole at the second strand of `W`. -/
def crossJW (y₁ y₂ Z W₁ : B) :
    Word ((strandObj y₁).tensor ((strandObj y₂).tensor ((strandObj Z).tensor ((strandObj W₁).tensor (holeObj (B := B))))))
      ((strandObj W₁).tensor ((holeObj (B := B)).tensor ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z))))) :=
  Word.comp (Word.comp (Word.comp (Word.whiskerL (strandObj y₁) (Word.assocInv (strandObj y₂) (strandObj Z) ((strandObj W₁).tensor holeObj)))
      (Word.assocInv (strandObj y₁) ((strandObj y₂).tensor (strandObj Z)) ((strandObj W₁).tensor holeObj)))
    (Word.braid ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z))) ((strandObj W₁).tensor holeObj)))
    (Word.assoc (strandObj W₁) holeObj ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z))))

/-- The crossing word re-bracketed `((U ⊗ a•) ⊙ a•) ⊙ (b ⊙ a)`. -/
def crossJW' (y₁ y₂ Z W₁ : B) :
    Word ((strandObj y₁).tensor ((strandObj y₂).tensor ((strandObj Z).tensor ((strandObj W₁).tensor (holeObj (B := B))))))
      ((strandObj W₁).tensor ((holeObj (B := B)).tensor ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z))))) :=
  Word.comp (Word.comp (Word.whiskerL (strandObj y₁) (Word.assocInv (strandObj y₂) (strandObj Z) ((strandObj W₁).tensor holeObj)))
      (Word.assocInv (strandObj y₁) ((strandObj y₂).tensor (strandObj Z)) ((strandObj W₁).tensor holeObj)))
    (Word.comp (Word.braid ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z))) ((strandObj W₁).tensor holeObj))
      (Word.assoc (strandObj W₁) holeObj ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z)))))

/-- The hexagon decomposition of the braid letter: `a ⊙ (U ⊗ b) ⊙ a• ⊙ (b ⊗ U) ⊙ a`. -/
def crossHexW (y₁ y₂ Z W₁ : B) :
    Word (((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z))).tensor ((strandObj W₁).tensor (holeObj (B := B))))
      (((strandObj W₁).tensor (holeObj (B := B))).tensor ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z)))) :=
  Word.comp (Word.assoc (strandObj y₁) ((strandObj y₂).tensor (strandObj Z)) ((strandObj W₁).tensor holeObj))
    (Word.comp (Word.whiskerL (strandObj y₁) (Word.braid ((strandObj y₂).tensor (strandObj Z)) ((strandObj W₁).tensor holeObj)))
      (Word.comp (Word.assocInv (strandObj y₁) ((strandObj W₁).tensor holeObj) ((strandObj y₂).tensor (strandObj Z)))
        (Word.comp (Word.whiskerR (Word.braid (strandObj y₁) ((strandObj W₁).tensor holeObj)) ((strandObj y₂).tensor (strandObj Z)))
          (Word.assoc ((strandObj W₁).tensor holeObj) (strandObj y₁) ((strandObj y₂).tensor (strandObj Z))))))

/-- The crossing word with the braid letter opened by the hexagon: `((U ⊗ a•) ⊙ a•) ⊙ (hex ⊙ a)`. -/
def crossHW (y₁ y₂ Z W₁ : B) :
    Word ((strandObj y₁).tensor ((strandObj y₂).tensor ((strandObj Z).tensor ((strandObj W₁).tensor (holeObj (B := B))))))
      ((strandObj W₁).tensor ((holeObj (B := B)).tensor ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z))))) :=
  Word.comp (Word.comp (Word.whiskerL (strandObj y₁) (Word.assocInv (strandObj y₂) (strandObj Z) ((strandObj W₁).tensor holeObj)))
      (Word.assocInv (strandObj y₁) ((strandObj y₂).tensor (strandObj Z)) ((strandObj W₁).tensor holeObj)))
    (Word.comp (crossHexW y₁ y₂ Z W₁) (Word.assoc (strandObj W₁) holeObj ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z)))))

/-- The unmerged crossing `β2 ⊙ β3`: the pair `(y₂, Z)` across `W` under `U_{y₁}`, then `y₁` across `W`. -/
def crossBW (y₁ y₂ Z W₁ : B) :
    Word ((strandObj y₁).tensor ((strandObj y₂).tensor ((strandObj Z).tensor ((strandObj W₁).tensor (holeObj (B := B))))))
      ((strandObj W₁).tensor ((holeObj (B := B)).tensor ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z))))) :=
  Word.comp
    (Word.whiskerL (strandObj y₁) (Word.comp (Word.assocInv (strandObj y₂) (strandObj Z) ((strandObj W₁).tensor holeObj))
      (Word.comp (Word.braid ((strandObj y₂).tensor (strandObj Z)) ((strandObj W₁).tensor holeObj)) (Word.assoc (strandObj W₁) holeObj ((strandObj y₂).tensor (strandObj Z))))))
    (Word.comp (Word.whiskerL (strandObj y₁) (Word.assocInv (strandObj W₁) holeObj ((strandObj y₂).tensor (strandObj Z))))
      (Word.comp (Word.assocInv (strandObj y₁) ((strandObj W₁).tensor holeObj) ((strandObj y₂).tensor (strandObj Z)))
        (Word.comp (Word.whiskerR (Word.braid (strandObj y₁) ((strandObj W₁).tensor holeObj)) ((strandObj y₂).tensor (strandObj Z)))
          (Word.comp (Word.assoc ((strandObj W₁).tensor holeObj) (strandObj y₁) ((strandObj y₂).tensor (strandObj Z)))
            (Word.assoc (strandObj W₁) holeObj ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z))))))))

/-- **The unmerging of the crossing** (G4's `unmergeT:s,jEb` cell at the strand `W₂`): the re-bracketing, the hexagon
`hexSVar₁` opening the braid letter, and the re-bracketing into `β2 ⊙ β3`, in the shape the generator writes. -/
noncomputable def unmergeIso (y₁ y₂ Z W₁ W₂ : B) :
    ((crossJW y₁ y₂ Z W₁).fill W₂).eval ≅ ((crossBW y₁ y₂ Z W₁).fill W₂).eval :=
  rebr ((crossJW y₁ y₂ Z W₁).fill W₂) ((crossJW' y₁ y₂ Z W₁).fill W₂) ≪≫
    (rebr ((crossBW y₁ y₂ Z W₁).fill W₂) ((crossHW y₁ y₂ Z W₁).fill W₂) ≪≫
      whiskerLeftIso ((𝟙 y₁ ⊗ₘ assocInv y₂ Z (W₁ ⊗ W₂)) ≫ assocInv y₁ (y₂ ⊗ Z) (W₁ ⊗ W₂))
        (whiskerRightIso (hexSVar₁ y₁ (y₂ ⊗ Z) (W₁ ⊗ W₂)).symm (assoc W₁ W₂ (y₁ ⊗ (y₂ ⊗ Z))))).symm

/-- **A box on the second strand of `W` passes the merged crossing as it passes `β2` then `β3`**: the unmerging is a
modification between the two transports (`rebr_transport` for the two bookkeeping cells, `hexSVar₁_isModif` for the hexagon). -/
theorem transport_unmerge_isModif (y₁ y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    IsModif (Word.transport g (crossJW y₁ y₂ Z W₁)) (Word.transport g (crossBW y₁ y₂ Z W₁))
      (unmergeIso y₁ y₂ Z W₁ W₂').hom (unmergeIso y₁ y₂ Z W₁ W₂).hom := by
  have hJ : IsModif (Word.transport g (crossJW y₁ y₂ Z W₁)) (Word.transport g (crossJW' y₁ y₂ Z W₁))
      (rebr ((crossJW y₁ y₂ Z W₁).fill W₂') ((crossJW' y₁ y₂ Z W₁).fill W₂') rfl).hom
      (rebr ((crossJW y₁ y₂ Z W₁).fill W₂) ((crossJW' y₁ y₂ Z W₁).fill W₂) rfl).hom :=
    rebr_transport g (crossJW y₁ y₂ Z W₁) (crossJW' y₁ y₂ Z W₁) rfl rfl
  have hB : IsModif (Word.transport g (crossBW y₁ y₂ Z W₁)) (Word.transport g (crossHW y₁ y₂ Z W₁))
      (rebr ((crossBW y₁ y₂ Z W₁).fill W₂') ((crossHW y₁ y₂ Z W₁).fill W₂') rfl).hom
      (rebr ((crossBW y₁ y₂ Z W₁).fill W₂) ((crossHW y₁ y₂ Z W₁).fill W₂) rfl).hom :=
    rebr_transport g (crossBW y₁ y₂ Z W₁) (crossHW y₁ y₂ Z W₁) rfl rfl
  have hHex := IsModif.whiskerLeft
    (Word.transport g (Word.comp (Word.whiskerL (strandObj y₁) (Word.assocInv (strandObj y₂) (strandObj Z) ((strandObj W₁).tensor holeObj)))
      (Word.assocInv (strandObj y₁) ((strandObj y₂).tensor (strandObj Z)) ((strandObj W₁).tensor holeObj))))
    (IsModif.whiskerRight (hexSVar₁_isModif (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 Z) (𝟙 W₁ ⊗ₘ g))
      (Word.transport g (Word.assoc (strandObj W₁) holeObj ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z))))))
  exact hJ.comp (hHex.comp (IsModif.symm hB))

/-! ### Two movers across one word

A box `f` and a crossing `g` on the same hole pass a word `w` in either order: the two pastings of their transports are
conjugate by a square `σ : f ⊙ g ≅ g' ⊙ f'` between the composites (the "swap of two movers" of the walks: `N` and `β2`
across `β4`). `Word.transport_natural` at `σ`, with `Word.transport_comp` on both sides. -/

/-- **The hexagon of two movers across a word**: for a square `σ : f ⊙ g ≅ g' ⊙ f'` of 1-cells on the hole, `σ` whiskered
by the word at `X''` followed by the pasting of the transports of `g'` then `f'` is the pasting of the transports of `f`
then `g` followed by the word at `X` whiskered by `σ` (the composition constraints `Obj.homComp` of the stacking at the
two composites around the pastings). -/
theorem transport_comp_hex {X X' X'' Y' : B} {f : X ⟶ X'} {g : X' ⟶ X''} {g' : X ⟶ Y'} {f' : Y' ⟶ X''}
    (σ : f ≫ g ≅ g' ≫ f') {s t : Obj (Option B)} (w : Word s t) :
    Obj.homMap σ.hom s ▷ (w.fill X'').eval ≫
        (whiskerRightIso (Obj.homComp g' f' s) (w.fill X'').eval ≪≫
          squarePaste (Word.transport g' w) (Word.transport f' w) ≪≫
          whiskerLeftIso (w.fill X).eval (Obj.homComp g' f' t).symm).hom =
      (whiskerRightIso (Obj.homComp f g s) (w.fill X'').eval ≪≫
          squarePaste (Word.transport f w) (Word.transport g w) ≪≫
          whiskerLeftIso (w.fill X).eval (Obj.homComp f g t).symm).hom ≫
        (w.fill X).eval ◁ Obj.homMap σ.hom t := by
  rw [← Word.transport_comp, ← Word.transport_comp]
  exact Word.transport_natural σ.hom w


/-! ### The walk hypotheses (v2)

The walk blocks rewrite with `swap_rest_of_inv_w<n>` and `split_rest_of_inv_w<n>` (`WalkNormal`), whose hypotheses are the
modifications above read by `IsModif.toH`/`IsModif.toH'` and brought to the generated shapes: the squares of the brick's
source word pasted as `squarePaste`, the interchange cell as G4 writes it (`tlComp₂₂ W₁ (blockInterchange g (sinkAtF F Z))`). -/

/-- **The swap hypothesis of the brick** for a box `g` on the second strand of `W`: the step `[g across Z] [brick⁻¹]
[g across the sink by interchange] = [g across the sink-first word] [brick⁻¹] [g across the crossing]` in the shape
`swap_rest_of_inv` consumes (`sinkAcrossZ₀'_isModif_W` read by `IsModif.toH`). -/
theorem sinkAcrossZ₀'_swapH {y₁ y₂ Z W₁ W₂ W₂' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (g : W₂ ⟶ W₂') :
    (sinkAcrossZ₀' F Z W₁ W₂).symm.hom ▷ (𝟙 W₁ ⊗ₘ (g ⊗ₘ 𝟙 Z)) ≫
        (squarePaste
          (compNat (compNat (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ Z (𝟙 W₁ ⊗ₘ g)))
              (slotKappaInv y₁ (y₂ ⊗ Z) (𝟙 W₁ ⊗ₘ g))) (braidNat (𝟙 (y₁ ⊗ (y₂ ⊗ Z))) (𝟙 W₁ ⊗ₘ g)))
            (assocNat (𝟙 W₁) g (𝟙 (y₁ ⊗ (y₂ ⊗ Z))))).symm
          (tlComp₂₂ W₁ (blockInterchange g (sinkAtF F Z)))).hom =
      (squarePaste (sinkBottomPast F (𝟙 Z ⊗ₘ (𝟙 W₁ ⊗ₘ g))).symm
          (compNat (braidNat (𝟙 Z) (𝟙 W₁ ⊗ₘ g)) (assocNat (𝟙 W₁) g (𝟙 Z))).symm).hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W₁ ⊗ₘ g)))) ◁ (sinkAcrossZ₀' F Z W₁ W₂').symm.hom := by
  have h := IsModif.toH (sinkAcrossZ₀'_isModif_W (Z := Z) (W₁ := W₁) F g)
  simpa only [squarePaste_eq_compNat_symm, Iso.symm_symm_eq, Iso.symm_hom, tlComp₂₂_eq_whiskerNatLeft,
    ← whiskerNatLeft_id_symm] using h



/-! ### The merge bookkeeping and the Step-B hypothesis (v3)

The walk blocks meet two conventions for the box's movers: `Word.transport` writes them as tensors of identities, the brick
`sinkAcrossZ₀'` (through `slotKappaInv`) with single identities on the bundles. `idMerge₃`, `crossMergeTgt` are the merges
between them; the four `*_merge_letter` lemmas push the merges through the letters of the brick's tower (`assocInvNat_natural`,
`braidNat_natural`, `assocNat_natural`), so that `crossTower_eq` identifies the tower with the transport of the crossing word
followed by one merge. `crossB3W`, `crossB2W` are the two letters of the unmerged crossing, `transB3`, `transB2`, `boxDownB3`,
`boxDownB2`, `unmergeR` G4's cells of the walk blocks with their 1-cells written out; `betaMerge_eq` cancels the merges on the
unmerged side, and `transport_unmerge_splitH` is the Step-B hypothesis in the shape `split_rest_of_inv`/`tlComp_lift_split`
consume. -/

/-- The nested identity merge `U_{y₁} ⊗ (U_{y₂} ⊗ U_Z) ≅ U_{y₁ ⊗ (y₂ ⊗ Z)}`. -/
def idMerge₃ (y₁ y₂ Z : B) : 𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 Z) ≅ 𝟙 (y₁ ⊗ (y₂ ⊗ Z)) :=
  tlWhisk y₁ ((tensorFun B).mapId (y₂, Z)) ≪≫ (tensorFun B).mapId (y₁, y₂ ⊗ Z)

theorem idMerge₃_hom (y₁ y₂ Z : B) : (idMerge₃ y₁ y₂ Z).hom =
    (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, Z)).hom) ≫ ((tensorFun B).mapId (y₁, y₂ ⊗ Z)).hom := rfl

/-- The merge of the box's target mover after the crossing, `U_{W₁} ⊗ (g ⊗ (U ⊗ (U ⊗ U))) ≅ U_{W₁} ⊗ (g ⊗ U)`. -/
def crossMergeTgt (y₁ y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    𝟙 W₁ ⊗ₘ (g ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 Z))) ≅ 𝟙 W₁ ⊗ₘ (g ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ Z))) :=
  tlWhisk W₁ ((tensorFun B).map₂Iso ((Iso.refl g).prod (idMerge₃ y₁ y₂ Z)))

/-- G4's merge of the box's target mover after the crossing, inverted, is `crossMergeTgt`. -/
theorem crossMerge_symm_eq (y₁ y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    (tlWhisk W₁ ((tensorFun B).map₂Iso ((Iso.refl g).prod (((tensorFun B).mapId (y₁, y₂ ⊗ Z)).symm ≪≫
        tlWhisk y₁ ((tensorFun B).mapId (y₂, Z)).symm)))).symm = crossMergeTgt y₁ y₂ Z W₁ g := by
  ext
  simp only [crossMergeTgt, tlWhisk, idMerge₃, Iso.symm_hom, PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_inv, Iso.prod_hom, Iso.refl_inv, Iso.refl_hom, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv]

theorem braidNat_merge_letter (y₁ y₂ Z : B) {W W' : B} (t : W ⟶ W') :
    braidNat (𝟙 (y₁ ⊗ (y₂ ⊗ Z))) t =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (idMerge₃ y₁ y₂ Z) (Iso.refl t))).symm (braid _ _) ≪≫
        braidNat (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 Z)) t ≪≫
        whiskerLeftIso (braid _ _) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl t) (idMerge₃ y₁ y₂ Z))) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
  rw [← braidNat_natural (idMerge₃ y₁ y₂ Z).hom (𝟙 t), ← Category.assoc, ← comp_whiskerRight,
    ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id, Category.comp_id, ← prod_id, PrelaxFunctor.map₂_id,
    id_whiskerRight, Category.id_comp]

theorem assocNat_merge_letter (y₁ y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    assocNat (𝟙 W₁) g (𝟙 (y₁ ⊗ (y₂ ⊗ Z))) =
      whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl (𝟙 W₁ ⊗ₘ g)) (idMerge₃ y₁ y₂ Z))).symm (assoc _ _ _) ≪≫
        assocNat (𝟙 W₁) g (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 Z)) ≪≫
        whiskerLeftIso (assoc _ _ _) (crossMergeTgt y₁ y₂ Z W₁ g) := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, tlWhisk, crossMergeTgt]
  rw [← assocNat_natural (𝟙 (𝟙 W₁)) (𝟙 g) (idMerge₃ y₁ y₂ Z).hom, ← prod_id, PrelaxFunctor.map₂_id, ← Category.assoc,
    ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp, prod_comp, Iso.inv_hom_id, Category.comp_id, ← prod_id,
    PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]

theorem slotKappaInv_merge_letter (y₁ y₂ Z : B) {W W' : B} (t : W ⟶ W') :
    slotKappaInv y₁ (y₂ ⊗ Z) t =
      whiskerRightIso (tlWhisk y₁ (tensorIdLeft y₂ Z t)).symm (assocInv _ _ _) ≪≫
        assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 Z) t ≪≫
        whiskerLeftIso (assocInv _ _ _) ((tensorFun B).map₂Iso (Iso.prod (idMerge₃ y₁ y₂ Z) (Iso.refl t))) := by
  have h : (tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ (tensorFun B).map₂ (((tensorFun B).mapId (y₂, Z)).hom ×ₘ 𝟙 t)) ▷
        assocInv y₁ (y₂ ⊗ Z) W' ≫ (assocInvNat (𝟙 y₁) (𝟙 (y₂ ⊗ Z)) t).hom =
      (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 Z) t).hom ≫ assocInv y₁ (y₂ ⊗ Z) W ◁
        (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, Z)).hom) ×ₘ 𝟙 t) :=
    assocInvNat_natural (𝟙 (𝟙 y₁)) ((tensorFun B).mapId (y₂, Z)).hom (𝟙 t)
  unfold slotKappaInv
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, tensorIdLeft, tlWhisk,
    idMerge₃_hom]
  rw [show ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, Z)).hom) ≫ ((tensorFun B).mapId (y₁, y₂ ⊗ Z)).hom) ×ₘ 𝟙 t
      = ((tensorFun B).map₂ (𝟙 (𝟙 y₁) ×ₘ ((tensorFun B).mapId (y₂, Z)).hom) ×ₘ 𝟙 t) ≫ (((tensorFun B).mapId (y₁, y₂ ⊗ Z)).hom ×ₘ 𝟙 t)
      from by rw [prod_comp]; simp,
    PrelaxFunctor.map₂_comp, whiskerLeft_comp, ← Category.assoc (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 Z) t).hom, ← h]
  simp only [← Category.assoc, ← comp_whiskerRight, ← PrelaxFunctor.map₂_comp]
  rw [prod_comp]; dsimp only
  rw [← PrelaxFunctor.map₂_comp, prod_comp]; dsimp only
  simp only [Category.comp_id, Iso.inv_hom_id]
  rw [← prod_id, PrelaxFunctor.map₂_id, ← prod_id, PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]

theorem whiskerNatLeft_slotKappaInv_letter (y₁ y₂ Z : B) {W W' : B} (t : W ⟶ W') :
    whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ Z t) =
      whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) (𝟙 Z) t) ≪≫
        whiskerLeftIso (𝟙 y₁ ⊗ₘ assocInv y₂ Z W) (tlWhisk y₁ (tensorIdLeft y₂ Z t)) := by
  unfold slotKappaInv
  rw [whiskerNatLeft_whiskerLeftIso]

theorem transport_crossJW_eq (y₁ y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    Word.transport g (crossJW y₁ y₂ Z W₁) =
      compNat (compNat (compNat (whiskerNatLeft (𝟙 y₁) (assocInvNat (𝟙 y₂) (𝟙 Z) (𝟙 W₁ ⊗ₘ g)))
          (assocInvNat (𝟙 y₁) (𝟙 y₂ ⊗ₘ 𝟙 Z) (𝟙 W₁ ⊗ₘ g))) (braidNat (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 Z)) (𝟙 W₁ ⊗ₘ g)))
        (assocNat (𝟙 W₁) g (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 Z))) := rfl

/-- The brick's four-letter tower is the transport of the crossing word followed by G4's merge of the target mover. -/
theorem crossTower_eq (y₁ y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    compNat (compNat (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ Z (𝟙 W₁ ⊗ₘ g)))
          (slotKappaInv y₁ (y₂ ⊗ Z) (𝟙 W₁ ⊗ₘ g))) (braidNat (𝟙 (y₁ ⊗ (y₂ ⊗ Z))) (𝟙 W₁ ⊗ₘ g)))
        (assocNat (𝟙 W₁) g (𝟙 (y₁ ⊗ (y₂ ⊗ Z)))) =
      Word.transport g (crossJW y₁ y₂ Z W₁) ≪≫
        whiskerLeftIso ((crossJW y₁ y₂ Z W₁).fill W₂).eval (crossMergeTgt y₁ y₂ Z W₁ g) := by
  rw [whiskerNatLeft_slotKappaInv_letter, slotKappaInv_merge_letter, braidNat_merge_letter,
    assocNat_merge_letter, compNat_cancel_mid', compNat_conj_last, compNat_cancel_mid', compNat_conj_last,
    compNat_cancel_mid', compNat_conj_last, transport_crossJW_eq]
  rfl

/-- The `β3` letter of the unmerged crossing: the pair `(y₂, Z)` across the bundle `W₁ ⊗ hole`. -/
def crossB3W (y₂ Z W₁ : B) :
    Word ((strandObj y₂).tensor ((strandObj Z).tensor ((strandObj W₁).tensor (holeObj (B := B)))))
      ((strandObj W₁).tensor ((holeObj (B := B)).tensor ((strandObj y₂).tensor (strandObj Z)))) :=
  Word.comp (Word.assocInv (strandObj y₂) (strandObj Z) ((strandObj W₁).tensor holeObj))
    (Word.comp (Word.braid ((strandObj y₂).tensor (strandObj Z)) ((strandObj W₁).tensor holeObj))
      (Word.assoc (strandObj W₁) holeObj ((strandObj y₂).tensor (strandObj Z))))

/-- The `β2` letter of the unmerged crossing: `y₁` across the bundle `W₁ ⊗ hole` under the pair. -/
def crossB2W (y₁ y₂ Z W₁ : B) :
    Word ((strandObj y₁).tensor ((strandObj W₁).tensor ((holeObj (B := B)).tensor ((strandObj y₂).tensor (strandObj Z)))))
      ((strandObj W₁).tensor ((holeObj (B := B)).tensor ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z))))) :=
  Word.comp (Word.whiskerL (strandObj y₁) (Word.assocInv (strandObj W₁) holeObj ((strandObj y₂).tensor (strandObj Z))))
    (Word.comp (Word.assocInv (strandObj y₁) ((strandObj W₁).tensor holeObj) ((strandObj y₂).tensor (strandObj Z)))
      (Word.comp (Word.whiskerR (Word.braid (strandObj y₁) ((strandObj W₁).tensor holeObj)) ((strandObj y₂).tensor (strandObj Z)))
        (Word.comp (Word.assoc ((strandObj W₁).tensor holeObj) (strandObj y₁) ((strandObj y₂).tensor (strandObj Z)))
          (Word.assoc (strandObj W₁) holeObj ((strandObj y₁).tensor ((strandObj y₂).tensor (strandObj Z)))))))

omit [Bicategory B] [BraidedMonoidalBicategory B] in
theorem crossBW_eq (y₁ y₂ Z W₁ : B) :
    crossBW y₁ y₂ Z W₁ = Word.comp (Word.whiskerL (strandObj y₁) (crossB3W y₂ Z W₁)) (crossB2W y₁ y₂ Z W₁) := rfl

/-- The box's transport along the `β3` letter, with the letter's 1-cells written out (G4's `Word.transport` cell). -/
noncomputable def transB3 (y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W₁ ⊗ₘ g))) ≫ (assocInv y₂ Z (W₁ ⊗ W₂') ≫ braid (y₂ ⊗ Z) (W₁ ⊗ W₂') ≫ assoc W₁ W₂' (y₂ ⊗ Z)) ≅
      (assocInv y₂ Z (W₁ ⊗ W₂) ≫ braid (y₂ ⊗ Z) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (y₂ ⊗ Z)) ≫ (𝟙 W₁ ⊗ₘ (g ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 Z))) :=
  Word.transport g (crossB3W y₂ Z W₁)

/-- The box's transport along the `β2` letter, with the letter's 1-cells written out (G4's `Word.transport` cell). -/
noncomputable def transB2 (y₁ y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    (𝟙 y₁ ⊗ₘ (𝟙 W₁ ⊗ₘ (g ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 Z)))) ≫
        ((𝟙 y₁ ⊗ₘ assocInv W₁ W₂' (y₂ ⊗ Z)) ≫ assocInv y₁ (W₁ ⊗ W₂') (y₂ ⊗ Z) ≫ (braid y₁ (W₁ ⊗ W₂') ⊗ₘ 𝟙 (y₂ ⊗ Z)) ≫
          assoc (W₁ ⊗ W₂') y₁ (y₂ ⊗ Z) ≫ assoc W₁ W₂' (y₁ ⊗ (y₂ ⊗ Z))) ≅
      ((𝟙 y₁ ⊗ₘ assocInv W₁ W₂ (y₂ ⊗ Z)) ≫ assocInv y₁ (W₁ ⊗ W₂) (y₂ ⊗ Z) ≫ (braid y₁ (W₁ ⊗ W₂) ⊗ₘ 𝟙 (y₂ ⊗ Z)) ≫
          assoc (W₁ ⊗ W₂) y₁ (y₂ ⊗ Z) ≫ assoc W₁ W₂ (y₁ ⊗ (y₂ ⊗ Z))) ≫
        (𝟙 W₁ ⊗ₘ (g ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ 𝟙 Z)))) :=
  Word.transport g (crossB2W y₁ y₂ Z W₁)

theorem transport_crossBW_eq (y₁ y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    Word.transport g (crossBW y₁ y₂ Z W₁) =
      compNat (whiskerNatLeft (𝟙 y₁) (transB3 y₂ Z W₁ g)) (transB2 y₁ y₂ Z W₁ g) := rfl

/-- G4's cell `N↓β3` with its merge: the box passes the `β3` letter backwards. -/
noncomputable def boxDownB3 (y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    (assocInv y₂ Z (W₁ ⊗ W₂) ≫ braid (y₂ ⊗ Z) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (y₂ ⊗ Z)) ≫ (𝟙 W₁ ⊗ₘ (g ⊗ₘ 𝟙 (y₂ ⊗ Z))) ≅
      (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W₁ ⊗ₘ g))) ≫ (assocInv y₂ Z (W₁ ⊗ W₂') ≫ braid (y₂ ⊗ Z) (W₁ ⊗ W₂') ≫ assoc W₁ W₂' (y₂ ⊗ Z)) :=
  whiskerLeftIso _ (tlWhisk W₁ ((tensorFun B).map₂Iso ((Iso.refl g).prod ((tensorFun B).mapId (y₂, Z)).symm))) ≪≫
    (transB3 y₂ Z W₁ g).symm

/-- G4's cell `N↓β2` with its two merges: the box passes the `β2` letter backwards. -/
noncomputable def boxDownB2 (y₁ y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    ((𝟙 y₁ ⊗ₘ assocInv W₁ W₂ (y₂ ⊗ Z)) ≫ assocInv y₁ (W₁ ⊗ W₂) (y₂ ⊗ Z) ≫ (braid y₁ (W₁ ⊗ W₂) ⊗ₘ 𝟙 (y₂ ⊗ Z)) ≫
          assoc (W₁ ⊗ W₂) y₁ (y₂ ⊗ Z) ≫ assoc W₁ W₂ (y₁ ⊗ (y₂ ⊗ Z))) ≫ (𝟙 W₁ ⊗ₘ (g ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ Z)))) ≅
      (𝟙 y₁ ⊗ₘ (𝟙 W₁ ⊗ₘ (g ⊗ₘ 𝟙 (y₂ ⊗ Z)))) ≫
        ((𝟙 y₁ ⊗ₘ assocInv W₁ W₂' (y₂ ⊗ Z)) ≫ assocInv y₁ (W₁ ⊗ W₂') (y₂ ⊗ Z) ≫ (braid y₁ (W₁ ⊗ W₂') ⊗ₘ 𝟙 (y₂ ⊗ Z)) ≫
          assoc (W₁ ⊗ W₂') y₁ (y₂ ⊗ Z) ≫ assoc W₁ W₂' (y₁ ⊗ (y₂ ⊗ Z))) :=
  whiskerLeftIso _ (tlWhisk W₁ ((tensorFun B).map₂Iso ((Iso.refl g).prod (((tensorFun B).mapId (y₁, y₂ ⊗ Z)).symm ≪≫
      tlWhisk y₁ ((tensorFun B).mapId (y₂, Z)).symm)))) ≪≫
    (transB2 y₁ y₂ Z W₁ g).symm ≪≫
    whiskerRightIso (tlWhisk y₁ (tlWhisk W₁ ((tensorFun B).map₂Iso ((Iso.refl g).prod ((tensorFun B).mapId (y₂, Z)).symm)))).symm _

theorem betaMerge_eq (y₁ y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    compNat (tlComp₂₂ y₁ (boxDownB3 y₂ Z W₁ g)).symm (boxDownB2 y₁ y₂ Z W₁ g).symm =
      compNat (whiskerNatLeft (𝟙 y₁) (transB3 y₂ Z W₁ g)) (transB2 y₁ y₂ Z W₁ g) ≪≫
        whiskerLeftIso _ (crossMergeTgt y₁ y₂ Z W₁ g) := by
  unfold boxDownB3 boxDownB2
  rw [← tlComp₂₂_symm]
  simp only [Iso.trans_symm, Iso.symm_symm_eq, whiskerLeftIso_symm'', whiskerRightIso_symm'', Iso.trans_assoc]
  rw [crossMerge_symm_eq, tlComp₂₂_whiskerLeft, tlWhisk_symm, compNat_cancel_mid, compNat_conj_last,
    tlComp₂₂_eq_whiskerNatLeft]

/-- The unmerging of the crossing with its 1-cells written out (G4's `unmergeT` cell at the strand `W₂`). -/
noncomputable def unmergeR (y₁ y₂ Z W₁ W₂ : B) :
    (((𝟙 y₁ ⊗ₘ assocInv y₂ Z (W₁ ⊗ W₂)) ≫ assocInv y₁ (y₂ ⊗ Z) (W₁ ⊗ W₂)) ≫ braid (y₁ ⊗ (y₂ ⊗ Z)) (W₁ ⊗ W₂)) ≫
        assoc W₁ W₂ (y₁ ⊗ (y₂ ⊗ Z)) ≅
      (𝟙 y₁ ⊗ₘ (assocInv y₂ Z (W₁ ⊗ W₂) ≫ braid (y₂ ⊗ Z) (W₁ ⊗ W₂) ≫ assoc W₁ W₂ (y₂ ⊗ Z))) ≫
        ((𝟙 y₁ ⊗ₘ assocInv W₁ W₂ (y₂ ⊗ Z)) ≫ assocInv y₁ (W₁ ⊗ W₂) (y₂ ⊗ Z) ≫ (braid y₁ (W₁ ⊗ W₂) ⊗ₘ 𝟙 (y₂ ⊗ Z)) ≫
          assoc (W₁ ⊗ W₂) y₁ (y₂ ⊗ Z) ≫ assoc W₁ W₂ (y₁ ⊗ (y₂ ⊗ Z))) :=
  unmergeIso y₁ y₂ Z W₁ W₂

/-- **The split hypothesis of the unmerging** for a box `g` on the second strand of `W`, in the shape
`split_rest_of_inv`/`tlComp_lift_split` consume: the unmerge of the crossing after the box has passed the brick's
crossing word (the tower of `sinkAcrossZ₀'_swapH`) equals the box passing G4's `β3`, `β2` cells after the unmerge. -/
theorem transport_unmerge_splitH (y₁ y₂ Z W₁ : B) {W₂ W₂' : B} (g : W₂ ⟶ W₂') :
    (unmergeR y₁ y₂ Z W₁ W₂).hom ▷ (𝟙 W₁ ⊗ₘ (g ⊗ₘ 𝟙 (y₁ ⊗ (y₂ ⊗ Z)))) ≫
        (squarePaste (tlComp₂₂ y₁ (boxDownB3 y₂ Z W₁ g)) (boxDownB2 y₁ y₂ Z W₁ g)).hom =
      (compNat (compNat (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ Z (𝟙 W₁ ⊗ₘ g)))
            (slotKappaInv y₁ (y₂ ⊗ Z) (𝟙 W₁ ⊗ₘ g))) (braidNat (𝟙 (y₁ ⊗ (y₂ ⊗ Z))) (𝟙 W₁ ⊗ₘ g)))
          (assocNat (𝟙 W₁) g (𝟙 (y₁ ⊗ (y₂ ⊗ Z))))).symm.hom ≫
        (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (𝟙 Z ⊗ₘ (𝟙 W₁ ⊗ₘ g)))) ◁ (unmergeR y₁ y₂ Z W₁ W₂').hom := by
  have h := (transport_unmerge_isModif y₁ y₂ Z W₁ g).postWhisker (crossMergeTgt y₁ y₂ Z W₁ g)
  have h' : IsModif
      (compNat (compNat (compNat (whiskerNatLeft (𝟙 y₁) (slotKappaInv y₂ Z (𝟙 W₁ ⊗ₘ g)))
          (slotKappaInv y₁ (y₂ ⊗ Z) (𝟙 W₁ ⊗ₘ g))) (braidNat (𝟙 (y₁ ⊗ (y₂ ⊗ Z))) (𝟙 W₁ ⊗ₘ g)))
        (assocNat (𝟙 W₁) g (𝟙 (y₁ ⊗ (y₂ ⊗ Z)))))
      (compNat (tlComp₂₂ y₁ (boxDownB3 y₂ Z W₁ g)).symm (boxDownB2 y₁ y₂ Z W₁ g).symm)
      (unmergeIso y₁ y₂ Z W₁ W₂').hom (unmergeIso y₁ y₂ Z W₁ W₂).hom := by
    rw [crossTower_eq, betaMerge_eq]
    exact h
  have h'' := IsModif.toH' h'
  simp only [squarePaste_eq_compNat_symm, Iso.symm_hom] at h'' ⊢
  exact h''



end Braided

end Cattrace.MonoidalBicategory

/-! ### The two-mover hexagon (Step D, v3)

`Obj.homSwap` is the swap of two movers on the hole written on the strands as G4 writes it (`tlComp₂₂` through each strand);
`Obj.homSwap_eq` identifies it with the conjugate of `Obj.homMap` by the composition constraints, and `transport_hex`,
`transport_hex_isModif`, `transport_hex_swapH` are the hexagon of `Word.transport_natural` at a composite mover, as a
modification and in the shape `swap_rest_of_inv` consumes. -/

namespace Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]
open MonoidalBicategory

theorem Obj.homMap_id {X X' : B} (f : X ⟶ X') : ∀ s : Obj (Option B), Obj.homMap (𝟙 f) s = 𝟙 (s.hom f)
  | .atom none => rfl
  | .atom (some _) => rfl
  | .tensor s t => by
      dsimp only [Obj.homMap, Obj.hom, Obj.fill, Obj.eval]
      rw [Obj.homMap_id f s, Obj.homMap_id f t, ← prod_id, PrelaxFunctor.map₂_id]
      rfl

theorem Obj.homMap_comp {X X' : B} {f f' f'' : X ⟶ X'} (α : f ⟶ f') (β : f' ⟶ f'') :
    ∀ s : Obj (Option B), Obj.homMap (α ≫ β) s = Obj.homMap α s ≫ Obj.homMap β s
  | .atom none => rfl
  | .atom (some _) => (Category.comp_id _).symm
  | .tensor s t => by
      dsimp only [Obj.homMap, Obj.hom, Obj.fill, Obj.eval]
      rw [Obj.homMap_comp α β s, Obj.homMap_comp α β t]
      erw [← PrelaxFunctor.map₂_comp, prod_comp]

/-- The 2-cell on the hole, iso-valued, placed on the strands. -/
def Obj.homMapIso {X X' : B} {f f' : X ⟶ X'} (α : f ≅ f') (s : Obj (Option B)) : s.hom f ≅ s.hom f' where
  hom := Obj.homMap α.hom s
  inv := Obj.homMap α.inv s
  hom_inv_id := by rw [← Obj.homMap_comp, α.hom_inv_id, Obj.homMap_id]
  inv_hom_id := by rw [← Obj.homMap_comp, α.inv_hom_id, Obj.homMap_id]

/-- **Two movers swap on the strands**: for `τ : g' ⊙ f' ≅ f ⊙ g` on the hole, the cell `s.hom g' ⊙ s.hom f' ≅ s.hom f ⊙
s.hom g`, written as G4 writes it: `tlComp₂₂` through each strand, the cell itself at the hole; on the other stackings the
conjugate of `homMap` by the composition constraints. -/
noncomputable def Obj.homSwap {X X' X'' Y' : B} {f : X ⟶ X'} {g : X' ⟶ X''} {g' : X ⟶ Y'} {f' : Y' ⟶ X''}
    (τ : g' ≫ f' ≅ f ≫ g) : ∀ s : Obj (Option B), s.hom g' ≫ s.hom f' ≅ s.hom f ≫ s.hom g
  | .atom none => τ
  | .atom (some _) => Iso.refl _
  | .tensor (.atom (some Y)) t => tlComp₂₂ Y (Obj.homSwap τ t)
  | .tensor (.atom none) t =>
      (Obj.homComp g' f' (.tensor (.atom none) t)).symm ≪≫ Obj.homMapIso τ (.tensor (.atom none) t) ≪≫
        Obj.homComp f g (.tensor (.atom none) t)
  | .tensor (.tensor s₁ s₂) t =>
      (Obj.homComp g' f' (.tensor (.tensor s₁ s₂) t)).symm ≪≫ Obj.homMapIso τ (.tensor (.tensor s₁ s₂) t) ≪≫
        Obj.homComp f g (.tensor (.tensor s₁ s₂) t)

theorem Obj.homSwap_tensor_some {X X' X'' Y' : B} {f : X ⟶ X'} {g : X' ⟶ X''} {g' : X ⟶ Y'} {f' : Y' ⟶ X''}
    (τ : g' ≫ f' ≅ f ≫ g) (Y : B) (t : Obj (Option B)) :
    Obj.homSwap τ (.tensor (.atom (some Y)) t) = tlComp₂₂ Y (Obj.homSwap τ t) := rfl

theorem Obj.homSwap_none {X X' X'' Y' : B} {f : X ⟶ X'} {g : X' ⟶ X''} {g' : X ⟶ Y'} {f' : Y' ⟶ X''}
    (τ : g' ≫ f' ≅ f ≫ g) : Obj.homSwap τ (.atom none) = τ := rfl

theorem map₂_comp_assoc' {C : Type*} [Bicategory C] {D : Type*} [Bicategory D] (F : C ⥤ᵖ D) {a b : C} {x y z : a ⟶ b}
    (η : x ⟶ y) (θ : y ⟶ z) {w : F.obj a ⟶ F.obj b} (h : F.map z ⟶ w) :
    F.map₂ η ≫ F.map₂ θ ≫ h = F.map₂ (η ≫ θ) ≫ h := by
  rw [PrelaxFunctor.map₂_comp, Category.assoc]

set_option linter.unusedSimpArgs false in
/-- `homSwap` is the conjugate of the hole 2-cell by the composition constraints of the stacking. -/
theorem Obj.homSwap_eq {X X' X'' Y' : B} {f : X ⟶ X'} {g : X' ⟶ X''} {g' : X ⟶ Y'} {f' : Y' ⟶ X''}
    (τ : g' ≫ f' ≅ f ≫ g) : ∀ s : Obj (Option B),
      Obj.homSwap τ s = (Obj.homComp g' f' s).symm ≪≫ Obj.homMapIso τ s ≪≫ Obj.homComp f g s
  | .atom none => by
      ext
      dsimp only [Obj.homSwap, Obj.homComp, Obj.homMapIso, Obj.homMap, Obj.hom, Obj.fill, Obj.eval]
      show τ.hom = 𝟙 (g' ≫ f') ≫ (τ.hom ≫ 𝟙 (f ≫ g))
      simp
  | .atom (some Y) => by
      ext
      dsimp only [Obj.homSwap, Obj.homComp, Obj.homMapIso, Obj.homMap, Obj.hom, Obj.fill, Obj.eval]
      show 𝟙 (𝟙 Y ≫ 𝟙 Y) = (λ_ (𝟙 Y)).hom ≫ (𝟙 (𝟙 Y) ≫ (λ_ (𝟙 Y)).inv)
      simp
  | .tensor (.atom (some Y)) t => by
      ext
      rw [Obj.homSwap_tensor_some, Obj.homSwap_eq τ t]
      show (tlComp₂₂ Y ((Obj.homComp g' f' t).symm ≪≫ Obj.homMapIso τ t ≪≫ Obj.homComp f g t)).hom =
        (((tensorFun B).mapComp (𝟙 Y ×ₘ Obj.hom g' t) (𝟙 Y ×ₘ Obj.hom f' t)).inv ≫
            (tensorFun B).map₂ ((λ_ (𝟙 Y)).hom ×ₘ (Obj.homComp g' f' t).inv)) ≫
          ((tensorFun B).map₂ (𝟙 (𝟙 Y) ×ₘ Obj.homMap τ.hom t) ≫
            ((tensorFun B).map₂ ((λ_ (𝟙 Y)).inv ×ₘ (Obj.homComp f g t).hom) ≫
              ((tensorFun B).mapComp (𝟙 Y ×ₘ Obj.hom f t) (𝟙 Y ×ₘ Obj.hom g t)).hom))
      simp only [tlComp₂₂, tensorLeftComp, tlWhisk, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
        PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
        Obj.homMapIso, Category.assoc, map₂_comp_assoc']
      have e : ((λ_ (𝟙 Y)).hom ×ₘ 𝟙 (Obj.hom g' t ≫ Obj.hom f' t)) ≫
            (𝟙 (𝟙 Y) ×ₘ ((Obj.homComp g' f' t).inv ≫ Obj.homMap τ.hom t ≫ (Obj.homComp f g t).hom)) ≫
              ((λ_ (𝟙 Y)).inv ×ₘ 𝟙 (Obj.hom f t ≫ Obj.hom g t)) =
          ((λ_ (𝟙 Y)).hom ×ₘ (Obj.homComp g' f' t).inv) ≫ (𝟙 (𝟙 Y) ×ₘ Obj.homMap τ.hom t) ≫
            ((λ_ (𝟙 Y)).inv ×ₘ (Obj.homComp f g t).hom) := by
        rw [prod_comp, prod_comp, prod_comp, prod_comp]
        dsimp only
        simp only [Category.id_comp, Category.comp_id, Category.assoc]
      rw [e]
  | .tensor (.atom none) t => rfl
  | .tensor (.tensor s₁ s₂) t => rfl

set_option linter.unusedSimpArgs false in
/-- **The two-mover hexagon of a coherence word**: for `τ : g' ⊙ f' ≅ f ⊙ g` on the hole, the transports of `g'`, `f'`
pasted, preceded by the swap on the source strands, equal the transports of `f`, `g` pasted, followed by the swap on the
target strands (`Word.transport_natural` of `τ⁻¹` at the composite movers, `Word.transport_comp`). -/
theorem transport_hex {X X' X'' Y' : B} {f : X ⟶ X'} {g : X' ⟶ X''} {g' : X ⟶ Y'} {f' : Y' ⟶ X''}
    (τ : g' ≫ f' ≅ f ≫ g) {s t : Obj (Option B)} (w : Word s t) :
    (Obj.homSwap τ s).inv ▷ (w.fill X'').eval ≫ (squarePaste (Word.transport g' w) (Word.transport f' w)).hom =
      (squarePaste (Word.transport f w) (Word.transport g w)).hom ≫ (w.fill X).eval ◁ (Obj.homSwap τ t).inv := by
  have hex := transport_comp_hex τ.symm w
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc] at hex
  have hex' := congrArg (fun z => z ≫ (w.fill X).eval ◁ (Obj.homComp g' f' t).hom) hex
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id] at hex'
  rw [Obj.homSwap_eq, Obj.homSwap_eq]
  simp only [Iso.trans_inv, Iso.symm_inv, Obj.homMapIso, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [hex', inv_hom_whiskerRight_assoc]
  simp only [whiskerLeft_comp, Category.assoc]

/-- The hexagon as a modification (`IsModif.of_hex`): `f` passes the word before or after swapping with `g`. -/
theorem transport_hex_isModif {X X' X'' Y' : B} {f : X ⟶ X'} {g : X' ⟶ X''} {g' : X ⟶ Y'} {f' : Y' ⟶ X''}
    (τ : g' ≫ f' ≅ f ≫ g) {s t : Obj (Option B)} (w : Word s t) :
    IsModif (compNat (Obj.homSwap τ s).symm (Word.transport f' w)) (compNat (Word.transport f w) (Obj.homSwap τ t).symm)
      (Word.transport g w).hom (Word.transport g' w).hom :=
  IsModif.of_hex (Iso.ext (by
    simpa only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] using transport_hex τ w))

/-- **The swap hypothesis of the two-mover hexagon**, in the shape `swap_rest_of_inv` consumes. -/
theorem transport_hex_swapH {X X' X'' Y' : B} {f : X ⟶ X'} {g : X' ⟶ X''} {g' : X ⟶ Y'} {f' : Y' ⟶ X''}
    (τ : g' ≫ f' ≅ f ≫ g) {s t : Obj (Option B)} (w : Word s t) :
    (Word.transport g' w).symm.hom ▷ t.hom f' ≫
        (squarePaste (Obj.homSwap τ s) (Word.transport f' w).symm).hom =
      (squarePaste (Word.transport f w).symm (Obj.homSwap τ t)).hom ≫ s.hom f ◁ (Word.transport g w).symm.hom := by
  simpa only [squarePaste_eq_compNat_symm, Iso.symm_symm_eq, Iso.symm_hom] using
    IsModif.toH (transport_hex_isModif τ w)

end Cattrace.BraidedMonoidalBicategory

