import Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Struct
import Cattrace.Bicategory.ComponentModification

/-!
# The slide side of the sink square, abstractly: three pastings of a unit-level cell with a carried 1-cell (any bicategory)

Three theorems over an ARBITRARY bicategory, proved, no `sorry`; no monoidal structure, one letter per cell (proved by SHEAF G4 hand UG, 2026-12-02),
in the namespace `Cattrace`. Their conclusions are equations with `natPaste`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`: a unit-level cell, then the carried 1-cell through the word, then a
merger) on the right; their only application is `sinkChiRhsNat` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.RhsNat`).

**The letter (N-R).** It is the name of the proposition `SinkChiRhsNat e f` of
`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.UnitCells`: the slide side `sinkChiRhs e f` of the sink square at `χ`
(`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi`) is `natPaste` of its unit-level cell `sinkChiRhsUnit f`, the pseudonaturality cell
`chiTgtNat e R R'` and the merger `sinkMerge f e`. The slide side is cut at three parts — its tail, its back and its head — and each of the three
theorems says that one part is a `natPaste`; the declaration docstrings name them so.

* `rhsNatTail_abs h3 h4` — the tail: from `h3`, the modification axiom (`IsModif`, `Cattrace.Bicategory.ComponentModification`) of a counit `ε2I`,
  `ε2V` against a pasting of two squares, and `h4`, the form `wq = (tid' ▷ qI) ; BI ; (qV ◁ tidL⁻¹)` of a square `wq`.
* `rhsNatBack_abs h2 hT` — the back: from `h2`, a square `bxd` written as a pasting `squarePaste bnx nb` between two 2-isomorphisms, and `hT`, a tail
  that is a `natPaste`.
* `rhsNatHead_abs h1 hB` — the head: from `h1`, a cell `SSR` split into a unit-level cell `E ◁ TUi` followed by a square `wn ▷ d`, and `hB`, a back
  that is a `natPaste`.

**Proof.** Interchanges (`whisker_exchange`, six in the module), the hypotheses, and coherence.

**The application.** `sinkChiRhsNat` takes `rhsNatTail_abs` with `h3` the landed `assocCounit_isModif (𝟙 R') (𝟙 R) e`
(`Cattrace.Bicategory.Monoidal.ModificationAxioms`) and `h4` the landed `whiskerNatRight_braidNat_id_id_weak R' R e`
(`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6fT20c`); `rhsNatBack_abs` with `h2` the landed
`braidNat_comp_id_weak R' (𝟙 R ⊗ₘ e) (runit R)` (`Cattrace.Bicategory.Monoidal.Weak.CyclicShiftMirrorSyllepsisMate.Region6e5a`); `rhsNatHead_abs` with
`h1` from `sinkSlideRight_split` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.SinkChi.RhsNat`).

**The class.** Any bicategory; nothing of a monoidal structure enters the statements or the proofs.

**Source.** No document states these lemmas.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

open MonoidalBicategory

/-- **The tail of (N-R), abstractly.** -/
theorem rhsNatTail_abs {C : Type u} [Bicategory.{w, v} C] {X2V X2I W' W i W'V W'I WV WI ii : C}
    {x' : X2V ⟶ X2I} {h : X2I ⟶ W'} {q : W' ⟶ W} {f : W ⟶ i} {aV' : X2V ⟶ W'V} {aV2 : W'V ⟶ X2V} {aI' : X2I ⟶ W'I}
    {aI2 : W'I ⟶ X2I} {z0 z1 : W'V ⟶ W'I} {qI : W'I ⟶ WI} {qV : W'V ⟶ WV} {y0 y1 : WV ⟶ WI} {RW' : W'I ⟶ W'}
    {RW : WI ⟶ W} {G' : WI ⟶ ii} {RI LI : ii ⟶ i} {fe : WV ⟶ ii}
    {ε2V : aV' ≫ aV2 ≅ 𝟙 X2V} {ε2I : aI' ≫ aI2 ≅ 𝟙 X2I} {an2 : z0 ≫ aI2 ≅ aV2 ≫ x'} {ain2 : x' ≫ aI' ≅ aV' ≫ z0}
    {tid' : z0 ≅ z1} {ρ2 : RW' ≅ aI2 ≫ h} {rq : qI ≫ RW ≅ RW' ≫ q} {BI : z1 ≫ qI ≅ qV ≫ y1} {wq : z0 ≫ qI ≅ qV ≫ y0}
    {tidL : y0 ≅ y1} {rn : G' ≫ RI ≅ RW ≫ f} {ubm : y1 ≫ G' ≅ fe} {υ : LI ≅ RI}
    (h3 : IsModif (compNat ain2 an2) (idNat x') ε2I.hom ε2V.hom)
    (h4 : wq.hom = tid'.hom ▷ qI ≫ BI.hom ≫ qV ◁ tidL.inv) :
    Iso.refl (x' ≫ h ≫ q ≫ f) ≪⊗≫ whiskerRightIso ε2V.symm (x' ≫ h ≫ q ≫ f) ≪⊗≫
        whiskerLeftIso aV' (whiskerRightIso (an2.symm ≪≫ whiskerRightIso tid' aI2) (h ≫ q ≫ f)) ≪⊗≫
        whiskerLeftIso (aV' ≫ z1) (whiskerRightIso ρ2.symm (q ≫ f)) ≪⊗≫
        whiskerLeftIso (aV' ≫ z1) (whiskerRightIso rq.symm f) ≪⊗≫
        whiskerLeftIso aV' (whiskerRightIso BI (RW ≫ f)) ≪⊗≫
        whiskerLeftIso (aV' ≫ qV ≫ y1) rn.symm ≪⊗≫
        whiskerLeftIso (aV' ≫ qV) (whiskerRightIso ubm RI) ≪⊗≫
        whiskerLeftIso (aV' ≫ qV ≫ fe) υ.symm ≪⊗≫ Iso.refl ((aV' ≫ qV) ≫ fe ≫ LI) =
      natPaste x'
        (Iso.refl (h ≫ q ≫ f) ≪⊗≫ whiskerRightIso ε2I.symm (h ≫ q ≫ f) ≪⊗≫
          whiskerLeftIso aI' (whiskerRightIso ρ2.symm (q ≫ f)) ≪⊗≫ whiskerLeftIso aI' (whiskerRightIso rq.symm f) ≪⊗≫
          whiskerLeftIso (aI' ≫ qI) rn.symm ≪⊗≫ whiskerLeftIso (aI' ≫ qI ≫ G') υ.symm ≪⊗≫
          Iso.refl ((aI' ≫ qI) ≫ G' ≫ LI))
        (compNat ain2 wq) (whiskerRightIso tidL G' ≪≫ ubm) := by
  have h3' := h3
  unfold IsModif at h3'
  simp only [compNat_hom, idNat_hom, Category.assoc] at h3'
  have h4' : tid'.hom ▷ qI ≫ BI.hom = wq.hom ≫ qV ◁ tidL.hom := by
    rw [h4]
    simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
  have key₃ : 𝟙 x' ⊗≫ ε2V.inv ▷ x' ⊗≫ aV' ◁ an2.inv ⊗≫ 𝟙 (aV' ≫ z0 ≫ aI2) =
      𝟙 x' ⊗≫ x' ◁ ε2I.inv ⊗≫ ain2.hom ▷ aI2 ⊗≫ 𝟙 (aV' ≫ z0 ≫ aI2) := by
    calc 𝟙 x' ⊗≫ ε2V.inv ▷ x' ⊗≫ aV' ◁ an2.inv ⊗≫ 𝟙 (aV' ≫ z0 ≫ aI2)
        = 𝟙 x' ⊗≫ x' ◁ (ε2I.inv ≫ ε2I.hom) ⊗≫ ε2V.inv ▷ x' ⊗≫ aV' ◁ an2.inv ⊗≫ 𝟙 (aV' ≫ z0 ≫ aI2) := by
          rw [Iso.inv_hom_id]
          bicategory
      _ = 𝟙 x' ⊗≫ x' ◁ ε2I.inv ⊗≫ (x' ◁ ε2I.hom ≫ (ρ_ x').hom ≫ (λ_ x').inv) ⊗≫ ε2V.inv ▷ x' ⊗≫ aV' ◁ an2.inv ⊗≫
            𝟙 (aV' ≫ z0 ≫ aI2) := by
          bicategory
      _ = 𝟙 x' ⊗≫ x' ◁ ε2I.inv ⊗≫
            ((α_ x' aI' aI2).inv ≫ ain2.hom ▷ aI2 ≫ (α_ aV' z0 aI2).hom ≫ aV' ◁ an2.hom ≫ (α_ aV' aV2 x').inv ≫
              ε2V.hom ▷ x') ⊗≫ ε2V.inv ▷ x' ⊗≫ aV' ◁ an2.inv ⊗≫ 𝟙 (aV' ≫ z0 ≫ aI2) := by
          rw [h3']
      _ = 𝟙 x' ⊗≫ x' ◁ ε2I.inv ⊗≫ ain2.hom ▷ aI2 ⊗≫ aV' ◁ an2.hom ⊗≫ (ε2V.hom ≫ ε2V.inv) ▷ x' ⊗≫ aV' ◁ an2.inv ⊗≫
            𝟙 (aV' ≫ z0 ≫ aI2) := by
          bicategory
      _ = 𝟙 x' ⊗≫ x' ◁ ε2I.inv ⊗≫ ain2.hom ▷ aI2 ⊗≫ aV' ◁ (an2.hom ≫ an2.inv) ⊗≫ 𝟙 (aV' ≫ z0 ≫ aI2) := by
          rw [Iso.hom_inv_id]
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]
          bicategory
  apply Iso.ext
  simp only [natPaste, compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  calc _ = (𝟙 x' ⊗≫ ε2V.inv ▷ x' ⊗≫ aV' ◁ an2.inv ⊗≫ 𝟙 (aV' ≫ z0 ≫ aI2)) ▷ (h ≫ q ≫ f) ⊗≫
          aV' ◁ (tid'.hom ▷ (aI2 ≫ h ≫ q ≫ f)) ⊗≫ (aV' ≫ z1) ◁ (ρ2.inv ▷ (q ≫ f)) ⊗≫ (aV' ≫ z1) ◁ (rq.inv ▷ f) ⊗≫
          aV' ◁ (BI.hom ▷ (RW ≫ f)) ⊗≫ (aV' ≫ qV ≫ y1) ◁ rn.inv ⊗≫
          (aV' ≫ qV) ◁ (ubm.hom ▷ RI ≫ fe ◁ υ.inv) ⊗≫ 𝟙 ((aV' ≫ qV) ≫ fe ≫ LI) := by
        bicategory
    _ = (𝟙 x' ⊗≫ x' ◁ ε2I.inv ⊗≫ ain2.hom ▷ aI2 ⊗≫ 𝟙 (aV' ≫ z0 ≫ aI2)) ▷ (h ≫ q ≫ f) ⊗≫
          aV' ◁ (tid'.hom ▷ (aI2 ≫ h ≫ q ≫ f)) ⊗≫ (aV' ≫ z1) ◁ (ρ2.inv ▷ (q ≫ f)) ⊗≫ (aV' ≫ z1) ◁ (rq.inv ▷ f) ⊗≫
          aV' ◁ (BI.hom ▷ (RW ≫ f)) ⊗≫ (aV' ≫ qV ≫ y1) ◁ rn.inv ⊗≫
          (aV' ≫ qV) ◁ ((y1 ≫ G') ◁ υ.inv ≫ ubm.hom ▷ LI) ⊗≫ 𝟙 ((aV' ≫ qV) ≫ fe ≫ LI) := by
        rw [key₃, ← whisker_exchange]
    _ = (𝟙 x' ⊗≫ x' ◁ ε2I.inv ⊗≫ ain2.hom ▷ aI2 ⊗≫ 𝟙 (aV' ≫ z0 ≫ aI2)) ▷ (h ≫ q ≫ f) ⊗≫
          aV' ◁ (tid'.hom ▷ (aI2 ≫ h ≫ q ≫ f)) ⊗≫ (aV' ≫ z1) ◁ (ρ2.inv ▷ (q ≫ f)) ⊗≫ (aV' ≫ z1) ◁ (rq.inv ▷ f) ⊗≫
          aV' ◁ (BI.hom ▷ (RW ≫ f) ≫ (qV ≫ y1) ◁ (𝟙 (RW ≫ f) ⊗≫ rn.inv ⊗≫ G' ◁ υ.inv ⊗≫ 𝟙 (G' ≫ LI))) ⊗≫
          (aV' ≫ qV) ◁ (ubm.hom ▷ LI) ⊗≫ 𝟙 ((aV' ≫ qV) ≫ fe ≫ LI) := by
        bicategory
    _ = (𝟙 x' ⊗≫ x' ◁ ε2I.inv ⊗≫ ain2.hom ▷ aI2 ⊗≫ 𝟙 (aV' ≫ z0 ≫ aI2)) ▷ (h ≫ q ≫ f) ⊗≫
          aV' ◁ (tid'.hom ▷ (aI2 ≫ h ≫ q ≫ f)) ⊗≫ (aV' ≫ z1) ◁ (ρ2.inv ▷ (q ≫ f)) ⊗≫ (aV' ≫ z1) ◁ (rq.inv ▷ f) ⊗≫
          aV' ◁ ((z1 ≫ qI) ◁ (𝟙 (RW ≫ f) ⊗≫ rn.inv ⊗≫ G' ◁ υ.inv ⊗≫ 𝟙 (G' ≫ LI)) ≫ BI.hom ▷ (G' ≫ LI)) ⊗≫
          (aV' ≫ qV) ◁ (ubm.hom ▷ LI) ⊗≫ 𝟙 ((aV' ≫ qV) ≫ fe ≫ LI) := by
        rw [← whisker_exchange]
    _ = (𝟙 x' ⊗≫ x' ◁ ε2I.inv ⊗≫ ain2.hom ▷ aI2 ⊗≫ 𝟙 (aV' ≫ z0 ≫ aI2)) ▷ (h ≫ q ≫ f) ⊗≫
          aV' ◁ (tid'.hom ▷ (aI2 ≫ h ≫ q ≫ f) ≫
            z1 ◁ (𝟙 (aI2 ≫ h ≫ q ≫ f) ⊗≫ ρ2.inv ▷ (q ≫ f) ⊗≫ rq.inv ▷ f ⊗≫ qI ◁ rn.inv ⊗≫ (qI ≫ G') ◁ υ.inv ⊗≫
              𝟙 (qI ≫ G' ≫ LI))) ⊗≫
          aV' ◁ (BI.hom ▷ (G' ≫ LI)) ⊗≫ (aV' ≫ qV) ◁ (ubm.hom ▷ LI) ⊗≫ 𝟙 ((aV' ≫ qV) ≫ fe ≫ LI) := by
        bicategory
    _ = (𝟙 x' ⊗≫ x' ◁ ε2I.inv ⊗≫ ain2.hom ▷ aI2 ⊗≫ 𝟙 (aV' ≫ z0 ≫ aI2)) ▷ (h ≫ q ≫ f) ⊗≫
          aV' ◁ (z0 ◁ (𝟙 (aI2 ≫ h ≫ q ≫ f) ⊗≫ ρ2.inv ▷ (q ≫ f) ⊗≫ rq.inv ▷ f ⊗≫ qI ◁ rn.inv ⊗≫ (qI ≫ G') ◁ υ.inv ⊗≫
              𝟙 (qI ≫ G' ≫ LI)) ≫
            tid'.hom ▷ (qI ≫ G' ≫ LI)) ⊗≫
          aV' ◁ (BI.hom ▷ (G' ≫ LI)) ⊗≫ (aV' ≫ qV) ◁ (ubm.hom ▷ LI) ⊗≫ 𝟙 ((aV' ≫ qV) ≫ fe ≫ LI) := by
        rw [← whisker_exchange]
    _ = 𝟙 (x' ≫ h ≫ q ≫ f) ⊗≫ x' ◁ (ε2I.inv ▷ (h ≫ q ≫ f)) ⊗≫
          (ain2.hom ▷ (aI2 ≫ h ≫ q ≫ f) ≫
            (aV' ≫ z0) ◁ (𝟙 (aI2 ≫ h ≫ q ≫ f) ⊗≫ ρ2.inv ▷ (q ≫ f) ⊗≫ rq.inv ▷ f ⊗≫ qI ◁ rn.inv ⊗≫ (qI ≫ G') ◁ υ.inv ⊗≫
              𝟙 (qI ≫ G' ≫ LI))) ⊗≫
          aV' ◁ ((tid'.hom ▷ qI ≫ BI.hom) ▷ (G' ≫ LI)) ⊗≫ (aV' ≫ qV) ◁ (ubm.hom ▷ LI) ⊗≫
          𝟙 ((aV' ≫ qV) ≫ fe ≫ LI) := by
        bicategory
    _ = 𝟙 (x' ≫ h ≫ q ≫ f) ⊗≫ x' ◁ (ε2I.inv ▷ (h ≫ q ≫ f)) ⊗≫
          ((x' ≫ aI') ◁ (𝟙 (aI2 ≫ h ≫ q ≫ f) ⊗≫ ρ2.inv ▷ (q ≫ f) ⊗≫ rq.inv ▷ f ⊗≫ qI ◁ rn.inv ⊗≫ (qI ≫ G') ◁ υ.inv ⊗≫
              𝟙 (qI ≫ G' ≫ LI)) ≫
            ain2.hom ▷ (qI ≫ G' ≫ LI)) ⊗≫
          aV' ◁ ((wq.hom ≫ qV ◁ tidL.hom) ▷ (G' ≫ LI)) ⊗≫ (aV' ≫ qV) ◁ (ubm.hom ▷ LI) ⊗≫
          𝟙 ((aV' ≫ qV) ≫ fe ≫ LI) := by
        rw [h4', ← whisker_exchange]
    _ = _ := by
        bicategory

/-- **The back of (N-R), abstractly**: the square of `b` at a composite (`h2`), then a tail that is a `natPaste` (`hT`). -/
theorem rhsNatBack_abs {C : Type u} [Bicategory.{w, v} C] {X1V X1I W W' X2V X2I i WV WI ii : C}
    {x : X1V ⟶ X1I} {d : X1I ⟶ W} {p : W ⟶ W'} {kI : X1I ⟶ X2I} {kV : X1V ⟶ X2V} {x' : X2V ⟶ X2I} {h : X2I ⟶ W'}
    {xd : X1V ⟶ W} {xh : X2V ⟶ W'} {s : W' ⟶ i} {tI : X2I ⟶ WI} {tV : X2V ⟶ WV} {y : WV ⟶ WI} {G' : WI ⟶ ii}
    {LI : ii ⟶ i} {fe : WV ⟶ ii}
    {trcx : x ≫ d ≅ xd} {bxd : xd ≫ p ≅ kV ≫ xh} {tlcx : x' ≫ h ≅ xh} {bnx : x ≫ kI ≅ kV ≫ x'} {nb : d ≫ p ≅ kI ≫ h}
    {P₃ : h ≫ s ≅ tI ≫ G' ≫ LI} {σ₃ : x' ≫ tI ≅ tV ≫ y} {m : y ≫ G' ≅ fe} {T : x' ≫ h ≫ s ≅ tV ≫ fe ≫ LI}
    (h2 : bxd = whiskerRightIso trcx.symm p ≪≫ squarePaste bnx nb ≪≫ whiskerLeftIso kV tlcx)
    (hT : T = natPaste x' P₃ σ₃ m) :
    Iso.refl (x ≫ d ≫ p ≫ s) ≪⊗≫ whiskerRightIso trcx (p ≫ s) ≪⊗≫ whiskerRightIso bxd s ≪⊗≫
        whiskerLeftIso kV (whiskerRightIso tlcx.symm s) ≪⊗≫ whiskerLeftIso kV T ≪⊗≫ Iso.refl ((kV ≫ tV) ≫ fe ≫ LI) =
      natPaste x
        (Iso.refl (d ≫ p ≫ s) ≪⊗≫ whiskerRightIso nb s ≪⊗≫ whiskerLeftIso kI P₃ ≪⊗≫ Iso.refl ((kI ≫ tI) ≫ G' ≫ LI))
        (compNat bnx σ₃) m := by
  subst h2
  subst hT
  apply Iso.ext
  simp only [natPaste, compNat_hom, squarePaste, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, bicategoricalIsoComp]
  calc _ = 𝟙 (x ≫ d ≫ p ≫ s) ⊗≫ (trcx.hom ≫ trcx.inv) ▷ (p ≫ s) ⊗≫ x ◁ (nb.hom ▷ s) ⊗≫ bnx.hom ▷ (h ≫ s) ⊗≫
          kV ◁ ((tlcx.hom ≫ tlcx.inv) ▷ s) ⊗≫ kV ◁ (x' ◁ P₃.hom) ⊗≫ kV ◁ (σ₃.hom ▷ (G' ≫ LI)) ⊗≫
          (kV ≫ tV) ◁ (m.hom ▷ LI) ⊗≫ 𝟙 ((kV ≫ tV) ≫ fe ≫ LI) := by
        bicategory
    _ = 𝟙 (x ≫ d ≫ p ≫ s) ⊗≫ x ◁ (nb.hom ▷ s) ⊗≫ (bnx.hom ▷ (h ≫ s) ≫ (kV ≫ x') ◁ P₃.hom) ⊗≫
          kV ◁ (σ₃.hom ▷ (G' ≫ LI)) ⊗≫ (kV ≫ tV) ◁ (m.hom ▷ LI) ⊗≫ 𝟙 ((kV ≫ tV) ≫ fe ≫ LI) := by
        rw [Iso.hom_inv_id, Iso.hom_inv_id]
        bicategory
    _ = 𝟙 (x ≫ d ≫ p ≫ s) ⊗≫ x ◁ (nb.hom ▷ s) ⊗≫ ((x ≫ kI) ◁ P₃.hom ≫ bnx.hom ▷ (tI ≫ G' ≫ LI)) ⊗≫
          kV ◁ (σ₃.hom ▷ (G' ≫ LI)) ⊗≫ (kV ≫ tV) ◁ (m.hom ▷ LI) ⊗≫ 𝟙 ((kV ≫ tV) ≫ fe ≫ LI) := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

/-- **The head of (N-R), abstractly**: the split slide (`h1`), a passenger `NS` on the sink, then a back that is a `natPaste`
(`hB`). -/
theorem rhsNatHead_abs {C : Type u} [Bicategory.{w, v} C] {A₀ A₁ W i X1V X1I WV WI ii : C}
    {E : A₀ ⟶ A₁} {lr : A₁ ⟶ W} {f s2 : W ⟶ i} {cI : A₁ ⟶ X1I} {cV : A₀ ⟶ X1V} {x : X1V ⟶ X1I} {d : X1I ⟶ W}
    {tI : X1I ⟶ WI} {tV : X1V ⟶ WV} {y : WV ⟶ WI} {G' : WI ⟶ ii} {LI : ii ⟶ i} {fe : WV ⟶ ii}
    {SSR : E ≫ lr ≅ cV ≫ x ≫ d} {TUi : lr ≅ cI ≫ d} {wn : E ≫ cI ≅ cV ≫ x} {NS : f ≅ s2}
    {P₂ : d ≫ s2 ≅ tI ≫ G' ≫ LI} {σ₂ : x ≫ tI ≅ tV ≫ y} {m : y ≫ G' ≅ fe} {BACK : x ≫ d ≫ s2 ≅ tV ≫ fe ≫ LI}
    (h1 : SSR = whiskerLeftIso E TUi ≪⊗≫ whiskerRightIso wn d ≪⊗≫ Iso.refl (cV ≫ x ≫ d))
    (hB : BACK = natPaste x P₂ σ₂ m) :
    Iso.refl (E ≫ lr ≫ f) ≪⊗≫ whiskerRightIso SSR f ≪⊗≫ whiskerLeftIso (cV ≫ x ≫ d) NS ≪⊗≫ whiskerLeftIso cV BACK ≪⊗≫
        Iso.refl ((cV ≫ tV) ≫ fe ≫ LI) =
      natPaste E
        (Iso.refl (lr ≫ f) ≪⊗≫ whiskerRightIso TUi f ≪⊗≫ whiskerLeftIso (cI ≫ d) NS ≪⊗≫ whiskerLeftIso cI P₂ ≪⊗≫
          Iso.refl ((cI ≫ tI) ≫ G' ≫ LI))
        (compNat wn σ₂) m := by
  subst h1
  subst hB
  apply Iso.ext
  simp only [natPaste, compNat_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    bicategoricalIsoComp]
  calc _ = 𝟙 (E ≫ lr ≫ f) ⊗≫ E ◁ (TUi.hom ▷ f) ⊗≫
          (wn.hom ▷ (d ≫ f) ≫ (cV ≫ x) ◁ (𝟙 (d ≫ f) ⊗≫ d ◁ NS.hom ⊗≫ P₂.hom ⊗≫ 𝟙 (tI ≫ G' ≫ LI))) ⊗≫
          cV ◁ (σ₂.hom ▷ (G' ≫ LI)) ⊗≫ (cV ≫ tV) ◁ (m.hom ▷ LI) ⊗≫ 𝟙 ((cV ≫ tV) ≫ fe ≫ LI) := by
        bicategory
    _ = 𝟙 (E ≫ lr ≫ f) ⊗≫ E ◁ (TUi.hom ▷ f) ⊗≫
          ((E ≫ cI) ◁ (𝟙 (d ≫ f) ⊗≫ d ◁ NS.hom ⊗≫ P₂.hom ⊗≫ 𝟙 (tI ≫ G' ≫ LI)) ≫ wn.hom ▷ (tI ≫ G' ≫ LI)) ⊗≫
          cV ◁ (σ₂.hom ▷ (G' ≫ LI)) ⊗≫ (cV ≫ tV) ◁ (m.hom ▷ LI) ⊗≫ 𝟙 ((cV ≫ tV) ≫ fe ≫ LI) := by
        rw [← whisker_exchange]
    _ = _ := by
        bicategory

end Cattrace
