import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f5c1x

/-!
# Region 6f₅c₁y: the two cells of a window gathered into one (generic)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand CS, 2026-12-02; rewrite B1.1 of block (B); `REMAINING_20261202.md`, U5). In the order
`blockReorderTgt` (Region6f₅c₁x) the cells `yb : y ≅ g ≫ f ≫ h` and `kill : k ≫ a₂ ≫ g ≅ a₂'` are consecutive and act on the window `k ≫ a₂ ≫ y`. Here
they are replaced by ONE cell `win : k ≫ a₂ ≫ y ≅ a₂' ≫ f ≫ h`:

* `blockReorderWin` — `blockReorderTgt` with the window as a single cell;
* `blockReorderTgt_eq_win` — the two agree when `win` is `yb` under `k ≫ a₂` followed by `kill` before `f ≫ h` (coherence).

A brick that rewrites the window (`bWin₁₁_left_eq_right` for B1.1) then acts by `rw` on the argument `win`. No monoidal structure enters.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

variable {C : Type u} [Bicategory.{w, v} C] {a b c c₁ c₂ c₃ d d' e e' z : C}
  {l₅ l₈ : a ⟶ b} {m : b ⟶ c} {t₅ : c ⟶ z} {a₁ : c ⟶ c₁} {a₁' : c₁ ⟶ c} {a₂ : c₁ ⟶ c₂} {y : c₂ ⟶ c₃} {s : c₃ ⟶ z}
  {g : c₂ ⟶ d} {f : d ⟶ d'} {h : d' ⟶ c₃} {u : d' ⟶ z} {p : a ⟶ e} {w : e ⟶ c₁} {v : e ⟶ e'} {k : e' ⟶ c₁} {a₂' : e' ⟶ d} {fin : a ⟶ z}

/-- The cells in the order `eig`, `nin`, `ι`, `six`, the counit `ε`, the window cell `win`, `sev`, `ten`. -/
def blockReorderWin (six : t₅ ≅ a₁ ≫ a₂ ≫ y ≫ s) (sev : h ≫ s ≅ u) (eig : l₅ ≅ l₈) (nin : l₈ ≫ m ≅ p ≫ w ≫ a₁')
    (ε : a₁' ≫ a₁ ≅ 𝟙 c₁) (ι : w ≅ v ≫ k) (win : k ≫ a₂ ≫ y ≅ a₂' ≫ f ≫ h) (ten : p ≫ v ≫ a₂' ≫ f ≫ u ≅ fin) : l₅ ≫ m ≫ t₅ ≅ fin :=
  Iso.refl _ ≪⊗≫ whiskerRightIso eig (m ≫ t₅) ≪⊗≫ whiskerRightIso nin t₅ ≪⊗≫ whiskerLeftIso p (whiskerRightIso ι (a₁' ≫ t₅)) ≪⊗≫
    whiskerLeftIso (p ≫ v ≫ k ≫ a₁') six ≪⊗≫ whiskerLeftIso (p ≫ v ≫ k) (whiskerRightIso ε (a₂ ≫ y ≫ s)) ≪⊗≫
    whiskerLeftIso (p ≫ v) (whiskerRightIso win s) ≪⊗≫ whiskerLeftIso (p ≫ v ≫ a₂' ≫ f) sev ≪⊗≫ ten ≪⊗≫ Iso.refl _

/-- `blockReorderTgt` with its cells `yb`, `kill` gathered into the window cell `win`. -/
theorem blockReorderTgt_eq_win (six : t₅ ≅ a₁ ≫ a₂ ≫ y ≫ s) (yb : y ≅ g ≫ f ≫ h) (sev : h ≫ s ≅ u) (eig : l₅ ≅ l₈) (nin : l₈ ≫ m ≅ p ≫ w ≫ a₁')
    (ε : a₁' ≫ a₁ ≅ 𝟙 c₁) (ι : w ≅ v ≫ k) (kill : k ≫ a₂ ≫ g ≅ a₂') (ten : p ≫ v ≫ a₂' ≫ f ≫ u ≅ fin) (win : k ≫ a₂ ≫ y ≅ a₂' ≫ f ≫ h)
    (hwin : win = Iso.refl _ ≪⊗≫ whiskerLeftIso (k ≫ a₂) yb ≪⊗≫ whiskerRightIso kill (f ≫ h) ≪⊗≫ Iso.refl _) :
    blockReorderTgt six yb sev eig nin ε ι kill ten = blockReorderWin six sev eig nin ε ι win ten := by
  subst hwin
  ext
  simp only [blockReorderTgt, blockReorderWin, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

end Cattrace
