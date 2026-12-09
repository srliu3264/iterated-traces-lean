import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Region 6f₅c₁x: a left block and a right block of cells commute, the counit astride them is postponed (generic)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; DESIGN57.md §7.6.P0 M-(B), rewrite B1.1; `REMAINING_20261202.md`,
block B1, U5). The reordering "Steps 8, 9 before Steps 6, 7, the kill before Step 7" of the path `cyclicShiftBHead₁`, stated once for arbitrary 1-cells
and 2-isomorphisms of a bicategory, so that its four interchanges are proved on words of single letters and not on the thirty-letter words of the path.

A word `l₅ ≫ m ≫ t₅`. On the right block `t₅` act `six : t₅ ≅ a₁ ≫ a₂ ≫ y ≫ s`, then `yb : y ≅ g ≫ f ≫ h`, then `sev : h ≫ s ≅ u`; on the left block
`l₅ ≫ m` act `eig : l₅ ≅ l₈`, then `nin : l₈ ≫ m ≅ p ≫ w ≫ a₁'`. Astride: the counit `ε : a₁' ≫ a₁ ≅ 𝟙` (it needs `a₁'` from `nin` and `a₁` from `six`).
Then `ι : w ≅ v ≫ k` on the left, `kill : k ≫ a₂ ≫ g ≅ a₂'` (it needs `k` from `ι`, `g` from `yb`), and `ten` to the end.

* `blockReorderSrc` — the order right block, left block, `ε`, `ι`, `kill`, `ten` (the order of `cyclicShiftBHStep₆ … ₁₀`);
* `blockReorderTgt` — the order `eig`, `nin`, `ι`, `six`, `ε`, `yb`, `kill`, `sev`, `ten`;
* `blockReorderSrc_eq_tgt` — they agree: four interchanges (`whisker_exchange`), coherence between.

No monoidal structure enters. Mirror (BB): the same lemma read in the opposite bicategory — the mirror path cites it with left and right exchanged, or its
own transcription.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

variable {C : Type u} [Bicategory.{w, v} C] {a b c c₁ c₂ c₃ d d' e e' z : C}
  {l₅ l₈ : a ⟶ b} {m : b ⟶ c} {t₅ : c ⟶ z} {a₁ : c ⟶ c₁} {a₁' : c₁ ⟶ c} {a₂ : c₁ ⟶ c₂} {y : c₂ ⟶ c₃} {s : c₃ ⟶ z}
  {g : c₂ ⟶ d} {f : d ⟶ d'} {h : d' ⟶ c₃} {u : d' ⟶ z} {p : a ⟶ e} {w : e ⟶ c₁} {v : e ⟶ e'} {k : e' ⟶ c₁} {a₂' : e' ⟶ d} {fin : a ⟶ z}

/-- The cells in the order: right block (`six`, `yb`, `sev`), left block (`eig`, `nin`), the counit `ε`, `ι`, `kill`, `ten`. -/
def blockReorderSrc (six : t₅ ≅ a₁ ≫ a₂ ≫ y ≫ s) (yb : y ≅ g ≫ f ≫ h) (sev : h ≫ s ≅ u) (eig : l₅ ≅ l₈) (nin : l₈ ≫ m ≅ p ≫ w ≫ a₁')
    (ε : a₁' ≫ a₁ ≅ 𝟙 c₁) (ι : w ≅ v ≫ k) (kill : k ≫ a₂ ≫ g ≅ a₂') (ten : p ≫ v ≫ a₂' ≫ f ≫ u ≅ fin) : l₅ ≫ m ≫ t₅ ≅ fin :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (l₅ ≫ m) six ≪⊗≫ whiskerLeftIso (l₅ ≫ m ≫ a₁ ≫ a₂) (whiskerRightIso yb s) ≪⊗≫
    whiskerLeftIso (l₅ ≫ m ≫ a₁ ≫ a₂ ≫ g ≫ f) sev ≪⊗≫ whiskerRightIso eig (m ≫ a₁ ≫ a₂ ≫ g ≫ f ≫ u) ≪⊗≫
    whiskerRightIso nin (a₁ ≫ a₂ ≫ g ≫ f ≫ u) ≪⊗≫ whiskerLeftIso (p ≫ w) (whiskerRightIso ε (a₂ ≫ g ≫ f ≫ u)) ≪⊗≫
    whiskerLeftIso p (whiskerRightIso ι (a₂ ≫ g ≫ f ≫ u)) ≪⊗≫ whiskerLeftIso (p ≫ v) (whiskerRightIso kill (f ≫ u)) ≪⊗≫ ten ≪⊗≫ Iso.refl _

/-- The cells in the order: `eig`, `nin`, `ι`, `six`, the counit `ε`, `yb`, `kill`, `sev`, `ten`. -/
def blockReorderTgt (six : t₅ ≅ a₁ ≫ a₂ ≫ y ≫ s) (yb : y ≅ g ≫ f ≫ h) (sev : h ≫ s ≅ u) (eig : l₅ ≅ l₈) (nin : l₈ ≫ m ≅ p ≫ w ≫ a₁')
    (ε : a₁' ≫ a₁ ≅ 𝟙 c₁) (ι : w ≅ v ≫ k) (kill : k ≫ a₂ ≫ g ≅ a₂') (ten : p ≫ v ≫ a₂' ≫ f ≫ u ≅ fin) : l₅ ≫ m ≫ t₅ ≅ fin :=
  Iso.refl _ ≪⊗≫ whiskerRightIso eig (m ≫ t₅) ≪⊗≫ whiskerRightIso nin t₅ ≪⊗≫ whiskerLeftIso p (whiskerRightIso ι (a₁' ≫ t₅)) ≪⊗≫
    whiskerLeftIso (p ≫ v ≫ k ≫ a₁') six ≪⊗≫ whiskerLeftIso (p ≫ v ≫ k) (whiskerRightIso ε (a₂ ≫ y ≫ s)) ≪⊗≫
    whiskerLeftIso (p ≫ v ≫ k ≫ a₂) (whiskerRightIso yb s) ≪⊗≫ whiskerLeftIso (p ≫ v) (whiskerRightIso kill (f ≫ h ≫ s)) ≪⊗≫
    whiskerLeftIso (p ≫ v ≫ a₂' ≫ f) sev ≪⊗≫ ten ≪⊗≫ Iso.refl _

/-- The two orders agree: the right block passes the left block, `ι` passes the counit and the right block, the counit passes `yb` and `sev`, `kill`
passes `sev`. -/
theorem blockReorderSrc_eq_tgt (six : t₅ ≅ a₁ ≫ a₂ ≫ y ≫ s) (yb : y ≅ g ≫ f ≫ h) (sev : h ≫ s ≅ u) (eig : l₅ ≅ l₈) (nin : l₈ ≫ m ≅ p ≫ w ≫ a₁')
    (ε : a₁' ≫ a₁ ≅ 𝟙 c₁) (ι : w ≅ v ≫ k) (kill : k ≫ a₂ ≫ g ≅ a₂') (ten : p ≫ v ≫ a₂' ≫ f ≫ u ≅ fin) :
    blockReorderSrc six yb sev eig nin ε ι kill ten = blockReorderTgt six yb sev eig nin ε ι kill ten := by
  ext
  simp only [blockReorderSrc, blockReorderTgt, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 (l₅ ≫ m ≫ t₅) ⊗≫
          ((l₅ ≫ m) ◁ (six.hom ⊗≫ (a₁ ≫ a₂) ◁ yb.hom ▷ s ⊗≫ (a₁ ≫ a₂ ≫ g ≫ f) ◁ sev.hom ⊗≫ 𝟙 (a₁ ≫ a₂ ≫ g ≫ f ≫ u)) ≫
            (eig.hom ▷ m ≫ nin.hom) ▷ (a₁ ≫ a₂ ≫ g ≫ f ≫ u)) ⊗≫
          (p ≫ w) ◁ ε.hom ▷ (a₂ ≫ g ≫ f ≫ u) ⊗≫ p ◁ ι.hom ▷ (a₂ ≫ g ≫ f ≫ u) ⊗≫ (p ≫ v) ◁ kill.hom ▷ (f ≫ u) ⊗≫ ten.hom ⊗≫ 𝟙 fin := by
        bicategory
    _ = 𝟙 (l₅ ≫ m ≫ t₅) ⊗≫
          ((eig.hom ▷ m ≫ nin.hom) ▷ t₅ ≫
            (p ≫ w ≫ a₁') ◁ (six.hom ⊗≫ (a₁ ≫ a₂) ◁ yb.hom ▷ s ⊗≫ (a₁ ≫ a₂ ≫ g ≫ f) ◁ sev.hom ⊗≫ 𝟙 (a₁ ≫ a₂ ≫ g ≫ f ≫ u))) ⊗≫
          (p ≫ w) ◁ ε.hom ▷ (a₂ ≫ g ≫ f ≫ u) ⊗≫ p ◁ ι.hom ▷ (a₂ ≫ g ≫ f ≫ u) ⊗≫ (p ≫ v) ◁ kill.hom ▷ (f ≫ u) ⊗≫ ten.hom ⊗≫ 𝟙 fin := by
        rw [whisker_exchange]
    _ = 𝟙 (l₅ ≫ m ≫ t₅) ⊗≫ eig.hom ▷ (m ≫ t₅) ⊗≫ nin.hom ▷ t₅ ⊗≫
          p ◁ (w ◁ (a₁' ◁ (six.hom ⊗≫ (a₁ ≫ a₂) ◁ yb.hom ▷ s ⊗≫ (a₁ ≫ a₂ ≫ g ≫ f) ◁ sev.hom ⊗≫ 𝟙 (a₁ ≫ a₂ ≫ g ≫ f ≫ u)) ⊗≫
              ε.hom ▷ (a₂ ≫ g ≫ f ≫ u) ⊗≫ 𝟙 (a₂ ≫ g ≫ f ≫ u)) ≫
            ι.hom ▷ (a₂ ≫ g ≫ f ≫ u)) ⊗≫
          (p ≫ v) ◁ kill.hom ▷ (f ≫ u) ⊗≫ ten.hom ⊗≫ 𝟙 fin := by
        bicategory
    _ = 𝟙 (l₅ ≫ m ≫ t₅) ⊗≫ eig.hom ▷ (m ≫ t₅) ⊗≫ nin.hom ▷ t₅ ⊗≫
          p ◁ (ι.hom ▷ (a₁' ≫ t₅) ≫
            (v ≫ k) ◁ (a₁' ◁ (six.hom ⊗≫ (a₁ ≫ a₂) ◁ yb.hom ▷ s ⊗≫ (a₁ ≫ a₂ ≫ g ≫ f) ◁ sev.hom ⊗≫ 𝟙 (a₁ ≫ a₂ ≫ g ≫ f ≫ u)) ⊗≫
              ε.hom ▷ (a₂ ≫ g ≫ f ≫ u) ⊗≫ 𝟙 (a₂ ≫ g ≫ f ≫ u))) ⊗≫
          (p ≫ v) ◁ kill.hom ▷ (f ≫ u) ⊗≫ ten.hom ⊗≫ 𝟙 fin := by
        rw [whisker_exchange]
    _ = 𝟙 (l₅ ≫ m ≫ t₅) ⊗≫ eig.hom ▷ (m ≫ t₅) ⊗≫ nin.hom ▷ t₅ ⊗≫ p ◁ ι.hom ▷ (a₁' ≫ t₅) ⊗≫ (p ≫ v ≫ k ≫ a₁') ◁ six.hom ⊗≫
          (p ≫ v ≫ k) ◁ ((a₁' ≫ a₁) ◁ (a₂ ◁ yb.hom ▷ s ⊗≫ (a₂ ≫ g ≫ f) ◁ sev.hom ⊗≫ 𝟙 (a₂ ≫ g ≫ f ≫ u)) ≫ ε.hom ▷ (a₂ ≫ g ≫ f ≫ u)) ⊗≫
          (p ≫ v) ◁ kill.hom ▷ (f ≫ u) ⊗≫ ten.hom ⊗≫ 𝟙 fin := by
        bicategory
    _ = 𝟙 (l₅ ≫ m ≫ t₅) ⊗≫ eig.hom ▷ (m ≫ t₅) ⊗≫ nin.hom ▷ t₅ ⊗≫ p ◁ ι.hom ▷ (a₁' ≫ t₅) ⊗≫ (p ≫ v ≫ k ≫ a₁') ◁ six.hom ⊗≫
          (p ≫ v ≫ k) ◁ (ε.hom ▷ (a₂ ≫ y ≫ s) ≫ 𝟙 c₁ ◁ (a₂ ◁ yb.hom ▷ s ⊗≫ (a₂ ≫ g ≫ f) ◁ sev.hom ⊗≫ 𝟙 (a₂ ≫ g ≫ f ≫ u))) ⊗≫
          (p ≫ v) ◁ kill.hom ▷ (f ≫ u) ⊗≫ ten.hom ⊗≫ 𝟙 fin := by
        rw [whisker_exchange]
    _ = 𝟙 (l₅ ≫ m ≫ t₅) ⊗≫ eig.hom ▷ (m ≫ t₅) ⊗≫ nin.hom ▷ t₅ ⊗≫ p ◁ ι.hom ▷ (a₁' ≫ t₅) ⊗≫ (p ≫ v ≫ k ≫ a₁') ◁ six.hom ⊗≫
          (p ≫ v ≫ k) ◁ ε.hom ▷ (a₂ ≫ y ≫ s) ⊗≫ (p ≫ v ≫ k ≫ a₂) ◁ yb.hom ▷ s ⊗≫
          (p ≫ v) ◁ ((k ≫ a₂ ≫ g) ◁ (f ◁ sev.hom) ≫ kill.hom ▷ (f ≫ u)) ⊗≫ ten.hom ⊗≫ 𝟙 fin := by
        bicategory
    _ = 𝟙 (l₅ ≫ m ≫ t₅) ⊗≫ eig.hom ▷ (m ≫ t₅) ⊗≫ nin.hom ▷ t₅ ⊗≫ p ◁ ι.hom ▷ (a₁' ≫ t₅) ⊗≫ (p ≫ v ≫ k ≫ a₁') ◁ six.hom ⊗≫
          (p ≫ v ≫ k) ◁ ε.hom ▷ (a₂ ≫ y ≫ s) ⊗≫ (p ≫ v ≫ k ≫ a₂) ◁ yb.hom ▷ s ⊗≫
          (p ≫ v) ◁ (kill.hom ▷ (f ≫ h ≫ s) ≫ a₂' ◁ (f ◁ sev.hom)) ⊗≫ ten.hom ⊗≫ 𝟙 fin := by
        rw [whisker_exchange]
    _ = _ := by
        bicategory

end Cattrace
