import Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidA
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# A box carried across a crossing: the abstract core with its hypotheses in the forms the library holds (any bicategory)

Three cells and one theorem over an arbitrary bicategory, proved, no `sorry` (proved by SHEAF G4 hand S1W, 2026-12-02). The theorem
is `crossA_whiskered` of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidA` — the box carried across a crossing, read
behind the 1-cell `r`, is a helper cell followed by the centrality (the statement the declaration docstrings call (A-w): part (A)
of the proof that the right scalar box crosses the braiding, whiskered) — with its five hypotheses derived from statements
written exactly as the library and the modules of the scalar boxes hold them, and with its conclusion written with explicit
associators.

The letters are those of `Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidA`, with `σ` now a composite of three letters
`a₁ ⊙ x₁ ⊙ a₂` and `K` its chain of three cells.

* `crossK μ k₂ k₃ : r ≅ (a₁ ⊙ x₁ ⊙ a₂) ⊙ R₁` — the block `K`: `μ : r ≅ a₁ ⊙ l`, then `a₁ ◁ k₂` (`k₂ : l ≅ x₁ ⊙ d`), then `(a₁ ⊙ x₁) ◁ k₃`
  (`k₃ : d ≅ a₂ ⊙ R₁`).
* `crossSigmaS e₁ e₂ e₃ t₁ : G₀ ⊙ (a₁ ⊙ x₁ ⊙ a₂) ≅ (a₁ ⊙ x₁ ⊙ a₂) ⊙ G₁` — the bare block carried through `σ`: three squares
  `e₁ : G₀ ⊙ a₁ ≅ a₁ ⊙ H₁`, `e₂ : H₁ ⊙ x₁ ≅ x₁ ⊙ H₂`, `e₃ : H₂ ⊙ a₂ ≅ a₂ ⊙ G₁'` and a last cell `t₁ : G₁' ≅ G₁`.
* `crossKRw β₀ β₁ K σₛ : r ⊙ Bx ≅ r ⊙ S₁` — THE HELPER CELL: `β₀⁻¹`, `G₀ ◁ K`, `σₛ ▷ R₁`, `σ ◁ β₁`, `K⁻¹ ▷ S₁` (the box `Bx` behind `r` is the
  box `S₁` behind `r`).
* `crossA_applied` — `r ◁ bn ; (r ⊙ b) ◁ TL = (crossKRw β₀ β₁ (crossK μ k₂ k₃) (crossSigmaS e₁ e₂ e₃ t₁)) ▷ b ; r ◁ cR`, with the
  associators of the bicategory written out, 2-cells `r ⊙ (Bx ⊙ b) ⟹ r ⊙ (b ⊙ S₂)`. Its hypotheses:
  `hnat`, `hN₁`, `hP₁`, `hN₂`, `hP₂`, `hβ₀`, `hβ₃` — the square `n` is natural at a 2-cell `m₁`, `m₂` and is a pasting at a composite
  (the two squares `N₁`, `N₂` are the pastings `P₁`, `P₂` of `n` with `nₛ`, with `bn`, between cells `u₁`, `u₂`, `v₁`, `v₂`, and `β₀`,
  `β₃` are `m₁`, `m₂` between those cells);
  `hΞ` — `n` is the chain `μ`, `k₂`, `k₃` (the block `K`), `ν⁻¹`, `ρ'`, `Sh⁻¹`, as an equation of 2-isomorphisms;
  `hS`, `hbI`, `ha₃ₛ` — the square `nₛ` of the bare block is `Sh`, the five squares `e₁ … e₅` along `a₁ ⊙ x₁ ⊙ a₂ ⊙ bU ⊙ a₃`, `Sh⁻¹`, where
  `e₄` and `a₃ₛ` are `bI` and `e₅` between the cells `t₁`, `t₂`;
  `hcR` — the box behind `R₁` passes `b` as the bare block does, associators explicit;
  `hk`, `hTL` — `kρ ; β₂ = a₃ ◁ β₃ ; (a₃ ⊙ g) ◁ TL ; ρ'⁻¹ ▷ S₂` for the cell `kρ = a₃ₛ⁻¹ ▷ g ; G₂ ◁ ρ'⁻¹`.

**The class.** Any bicategory.

**Proof.** One application of `crossA_whiskered`; each of its hypotheses is brought to the form above by coherence of the
bicategory, cancellations of an isomorphism against its inverse and the hypotheses `hnat … hTL`. No landed fact of the library is
used.

**Source.** No document states it; it is a formal pasting.

**The consumer.** `crossBraidA` (`Cattrace.Bicategory.Monoidal.ShadowEvents.ScalarTail.Lower.CrossBraidAMain`) is one application: there the
hypotheses are the naturality of the braiding's square in 2-cells and at a composite, the proposition `BraidNatRunitWeak` unfolded,
the modification axiom of the hexagon variation `Ŝ` at a scalar, and the unit square and the mate square of the right scalar box.
`crossB_applied` (`Cattrace.Paper.UmbraSquareBWeak.ScalarTail.Lower.CrossBraidBGlue`) uses the three cells.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

section

variable {C : Type u} [Bicategory.{w, v} C]

/-- The block `K : r ≅ (a₁ ≫ x₁ ≫ a₂) ≫ R₁` of the unit leaf's chain (its first three cells), with letters. -/
def crossK {x p1 p2 x3 a : C} {r : x ⟶ a} {a₁ : x ⟶ p1} {x₁ : p1 ⟶ p2} {a₂ : p2 ⟶ x3} {l : p1 ⟶ a} {d : p2 ⟶ a}
    {R₁ : x3 ⟶ a} (μ : r ≅ a₁ ≫ l) (k₂ : l ≅ x₁ ≫ d) (k₃ : d ≅ a₂ ≫ R₁) : r ≅ (a₁ ≫ x₁ ≫ a₂) ≫ R₁ :=
  μ ≪⊗≫ whiskerLeftIso a₁ k₂ ≪⊗≫ whiskerLeftIso (a₁ ≫ x₁) k₃ ≪⊗≫ Iso.refl ((a₁ ≫ x₁ ≫ a₂) ≫ R₁)

/-- The bare scalar block carried through `σ = a₁ ≫ x₁ ≫ a₂` (three squares and a unit constraint), with letters. -/
def crossSigmaS {x p1 p2 x3 : C} {a₁ : x ⟶ p1} {x₁ : p1 ⟶ p2} {a₂ : p2 ⟶ x3} {G₀ : x ⟶ x} {H₁ : p1 ⟶ p1}
    {H₂ : p2 ⟶ p2} {G₁' G₁ : x3 ⟶ x3} (e₁ : G₀ ≫ a₁ ≅ a₁ ≫ H₁) (e₂ : H₁ ≫ x₁ ≅ x₁ ≫ H₂) (e₃ : H₂ ≫ a₂ ≅ a₂ ≫ G₁')
    (t₁ : G₁' ≅ G₁) : G₀ ≫ (a₁ ≫ x₁ ≫ a₂) ≅ (a₁ ≫ x₁ ≫ a₂) ≫ G₁ :=
  Iso.refl (G₀ ≫ (a₁ ≫ x₁ ≫ a₂)) ≪⊗≫ whiskerRightIso e₁ (x₁ ≫ a₂) ≪⊗≫ whiskerLeftIso a₁ (whiskerRightIso e₂ a₂) ≪⊗≫
    whiskerLeftIso (a₁ ≫ x₁) e₃ ≪⊗≫ whiskerLeftIso (a₁ ≫ x₁ ≫ a₂) t₁ ≪⊗≫ Iso.refl ((a₁ ≫ x₁ ≫ a₂) ≫ G₁)

/-- The helper cell `KRw : r ≫ Bx ≅ r ≫ S₁` of part (A), with letters: `β₀⁻¹`, `K`, `σₛ`, `β₁`, `K⁻¹`. -/
def crossKRw {x a x3 : C} {r : x ⟶ a} {σ : x ⟶ x3} {R₁ : x3 ⟶ a} {G₀ : x ⟶ x} {G₁ : x3 ⟶ x3} {Bx S₁ : a ⟶ a}
    (β₀ : G₀ ≫ r ≅ r ≫ Bx) (β₁ : G₁ ≫ R₁ ≅ R₁ ≫ S₁) (K : r ≅ σ ≫ R₁) (σₛ : G₀ ≫ σ ≅ σ ≫ G₁) : r ≫ Bx ≅ r ≫ S₁ :=
  β₀.symm ≪⊗≫ whiskerLeftIso G₀ K ≪⊗≫ whiskerRightIso σₛ R₁ ≪⊗≫ whiskerLeftIso σ β₁ ≪⊗≫ whiskerRightIso K.symm S₁

/-- **(A-w) from the landed forms**, abstractly. -/
theorem crossA_applied {x p1 p2 a y x3 t3 t2 : C}
    {r : x ⟶ a} {b : a ⟶ y} {Bb : x ⟶ t2} {g : t2 ⟶ y}
    {a₁ : x ⟶ p1} {x₁ : p1 ⟶ p2} {a₂ : p2 ⟶ x3} {l : p1 ⟶ a} {d : p2 ⟶ a}
    {R₁ : x3 ⟶ a} {bU : x3 ⟶ t3} {R₂ : t3 ⟶ y} {a₃ : t3 ⟶ t2}
    {G₀ : x ⟶ x} {H₁ : p1 ⟶ p1} {H₂ : p2 ⟶ p2} {G₁' G₁ : x3 ⟶ x3} {G₂' G₂ : t3 ⟶ t3} {G₃ : t2 ⟶ t2}
    {Bx S₁ : a ⟶ a} {S₂ Q : y ⟶ y} {c₁ c₂ : x ⟶ a} {d₁ d₂ : t2 ⟶ y}
    (β₀ : G₀ ≫ r ≅ r ≫ Bx) (bn : Bx ≫ b ≅ b ≫ Q)
    (β₁ : G₁ ≫ R₁ ≅ R₁ ≫ S₁) (β₂ : G₂ ≫ R₂ ≅ R₂ ≫ S₂) (β₃ : G₃ ≫ g ≅ g ≫ Q)
    (n : r ≫ b ≅ Bb ≫ g) (nₛ : G₀ ≫ Bb ≅ Bb ≫ G₃)
    (μ : r ≅ a₁ ≫ l) (k₂ : l ≅ x₁ ≫ d) (k₃ : d ≅ a₂ ≫ R₁)
    (ν : bU ≫ R₂ ≅ R₁ ≫ b) (ρ' : R₂ ≅ a₃ ≫ g) (Sh : Bb ≅ a₁ ≫ x₁ ≫ a₂ ≫ bU ≫ a₃)
    (e₁ : G₀ ≫ a₁ ≅ a₁ ≫ H₁) (e₂ : H₁ ≫ x₁ ≅ x₁ ≫ H₂) (e₃ : H₂ ≫ a₂ ≅ a₂ ≫ G₁')
    (e₄ : G₁' ≫ bU ≅ bU ≫ G₂') (e₅ : G₂' ≫ a₃ ≅ a₃ ≫ G₃)
    (t₁ : G₁' ≅ G₁) (t₂ : G₂' ≅ G₂) (bI : G₁ ≫ bU ≅ bU ≫ G₂) (a₃ₛ : G₂ ≫ a₃ ≅ a₃ ≫ G₃)
    (cR : S₁ ≫ b ≅ b ≫ S₂) (TL : Q ≅ S₂)
    (u₁ : G₀ ≫ r ≅ c₁) (u₂ : r ≫ Bx ≅ c₂) (m₁ : c₁ ⟶ c₂) (v₁ : G₃ ≫ g ≅ d₁) (v₂ : g ≫ Q ≅ d₂) (m₂ : d₁ ⟶ d₂)
    (N₁ : c₁ ≫ b ≅ Bb ≫ d₁) (N₂ : c₂ ≫ b ≅ Bb ≫ d₂)
    (P₁ : (G₀ ≫ r) ≫ b ≅ Bb ≫ (G₃ ≫ g)) (P₂ : (r ≫ Bx) ≫ b ≅ Bb ≫ (g ≫ Q))
    (kρ : (a₃ ≫ G₃) ≫ g ⟶ G₂ ≫ R₂)
    (hnat : m₁ ▷ b ≫ N₂.hom = N₁.hom ≫ Bb ◁ m₂)
    (hN₁ : N₁.hom = u₁.inv ▷ b ≫ P₁.hom ≫ Bb ◁ v₁.hom)
    (hP₁ : P₁.hom = (α_ G₀ r b).hom ≫ G₀ ◁ n.hom ≫ (α_ G₀ Bb g).inv ≫ nₛ.hom ▷ g ≫ (α_ Bb G₃ g).hom)
    (hN₂ : N₂.hom = u₂.inv ▷ b ≫ P₂.hom ≫ Bb ◁ v₂.hom)
    (hP₂ : P₂.hom = (α_ r Bx b).hom ≫ r ◁ bn.hom ≫ (α_ r b Q).inv ≫ n.hom ▷ Q ≫ (α_ Bb g Q).hom)
    (hβ₀ : β₀.hom = u₁.hom ≫ m₁ ≫ u₂.inv) (hβ₃ : β₃.hom = v₁.hom ≫ m₂ ≫ v₂.inv)
    (hΞ : n = whiskerRightIso μ b ≪⊗≫ whiskerLeftIso a₁ (whiskerRightIso k₂ b) ≪⊗≫
      whiskerLeftIso (a₁ ≫ x₁) (whiskerRightIso k₃ b) ≪⊗≫ whiskerLeftIso (a₁ ≫ x₁ ≫ a₂) ν.symm ≪⊗≫
      whiskerLeftIso (a₁ ≫ x₁ ≫ a₂ ≫ bU) ρ' ≪⊗≫ whiskerRightIso Sh.symm g)
    (hS : nₛ.hom = 𝟙 (G₀ ≫ Bb) ⊗≫ G₀ ◁ Sh.hom ⊗≫ e₁.hom ▷ (x₁ ≫ a₂ ≫ bU ≫ a₃) ⊗≫
      a₁ ◁ (e₂.hom ▷ (a₂ ≫ bU ≫ a₃)) ⊗≫ a₁ ◁ x₁ ◁ (e₃.hom ▷ (bU ≫ a₃)) ⊗≫ a₁ ◁ x₁ ◁ a₂ ◁ (e₄.hom ▷ a₃) ⊗≫
      a₁ ◁ x₁ ◁ a₂ ◁ bU ◁ e₅.hom ⊗≫ Sh.inv ▷ G₃ ⊗≫ 𝟙 (Bb ≫ G₃))
    (hbI : e₄ = whiskerRightIso t₁ bU ≪≫ bI ≪≫ whiskerLeftIso bU t₂.symm)
    (ha₃ₛ : a₃ₛ = whiskerRightIso t₂.symm a₃ ≪≫ e₅)
    (hcR : β₁.hom ▷ b ≫ (α_ R₁ S₁ b).hom ≫ R₁ ◁ cR.hom =
      (α_ G₁ R₁ b).hom ≫ G₁ ◁ ν.inv ≫ (α_ G₁ bU R₂).inv ≫ bI.hom ▷ R₂ ≫ (α_ bU G₂ R₂).hom ≫ bU ◁ β₂.hom ≫
        (α_ bU R₂ S₂).inv ≫ ν.hom ▷ S₂ ≫ (α_ R₁ b S₂).hom)
    (hk : kρ = a₃ₛ.inv ▷ g ≫ (α_ G₂ a₃ g).hom ≫ G₂ ◁ ρ'.inv)
    (hTL : kρ ≫ β₂.hom =
      (α_ a₃ G₃ g).hom ≫ a₃ ◁ β₃.hom ≫ (α_ a₃ g Q).inv ≫ (a₃ ≫ g) ◁ TL.hom ≫ ρ'.inv ▷ S₂) :
    r ◁ bn.hom ≫ (α_ r b Q).inv ≫ (r ≫ b) ◁ TL.hom ≫ (α_ r b S₂).hom =
      (α_ r Bx b).inv ≫ (crossKRw β₀ β₁ (crossK μ k₂ k₃) (crossSigmaS e₁ e₂ e₃ t₁)).hom ▷ b ≫ (α_ r S₁ b).hom ≫
        r ◁ cR.hom := by
  refine Eq.trans ?_ ((crossA_whiskered β₀ bn β₁ β₂ β₃ n nₛ (crossK μ k₂ k₃) ν ρ'
    (Sh ≪⊗≫ Iso.refl ((a₁ ≫ x₁ ≫ a₂) ≫ bU ≫ a₃)) (crossSigmaS e₁ e₂ e₃ t₁) bI a₃ₛ cR TL ?_ ?_ ?_ ?_ ?_).trans ?_)
  · -- the left side, associators explicit
    bicategory
  · -- hN
    have e1 : P₁.hom = u₁.hom ▷ b ≫ N₁.hom ≫ Bb ◁ v₁.inv := by
      rw [hN₁]
      simp
    have e2 : P₂.hom = u₂.hom ▷ b ≫ N₂.hom ≫ Bb ◁ v₂.inv := by
      rw [hN₂]
      simp
    have L : (𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ G₀ ◁ n.hom ⊗≫ nₛ.hom ▷ g ⊗≫ Bb ◁ β₃.hom ⊗≫ 𝟙 (Bb ≫ (g ≫ Q)) :
          G₀ ≫ (r ≫ b) ⟶ Bb ≫ (g ≫ Q)) = (α_ G₀ r b).inv ≫ P₁.hom ≫ Bb ◁ β₃.hom := by
      rw [hP₁]
      bicategory
    have R : (𝟙 (G₀ ≫ (r ≫ b)) ⊗≫ β₀.hom ▷ b ⊗≫ r ◁ bn.hom ⊗≫ n.hom ▷ Q ⊗≫ 𝟙 (Bb ≫ (g ≫ Q)) :
          G₀ ≫ (r ≫ b) ⟶ Bb ≫ (g ≫ Q)) = (α_ G₀ r b).inv ≫ β₀.hom ▷ b ≫ P₂.hom := by
      rw [hP₂]
      bicategory
    rw [L, R, e1, e2, hβ₀, hβ₃]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc]
    rw [reassoc_of% hnat]
  · -- hΞ
    rw [hΞ]
    simp only [crossK, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · -- hS
    subst hbI ha₃ₛ
    rw [hS]
    simp only [crossSigmaS, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv,
      whiskerLeftIso_hom, whiskerRightIso_hom, bicategoricalIsoComp]
    bicategory
  · -- hcR
    symm
    calc _ = (β₁.hom ▷ b ≫ (α_ R₁ S₁ b).hom ≫ R₁ ◁ cR.hom) ⊗≫ ν.inv ▷ S₂ ⊗≫ 𝟙 (bU ≫ (R₂ ≫ S₂)) := by
          bicategory
      _ = 𝟙 ((G₁ ≫ R₁) ≫ b) ⊗≫ G₁ ◁ ν.inv ⊗≫ bI.hom ▷ R₂ ⊗≫ bU ◁ β₂.hom ⊗≫ (ν.hom ≫ ν.inv) ▷ S₂ ⊗≫
            𝟙 (bU ≫ (R₂ ≫ S₂)) := by
          rw [hcR]
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]
          bicategory
  · -- hTL
    have hc : a₃ₛ.hom ≫ a₃ₛ.inv = 𝟙 _ := Iso.hom_inv_id _
    calc _ = 𝟙 (G₂ ≫ R₂) ⊗≫ G₂ ◁ ρ'.hom ⊗≫ a₃ₛ.hom ▷ g ⊗≫
            ((α_ a₃ G₃ g).hom ≫ a₃ ◁ β₃.hom ≫ (α_ a₃ g Q).inv ≫ (a₃ ≫ g) ◁ TL.hom ≫ ρ'.inv ▷ S₂) ⊗≫
            ρ'.hom ▷ S₂ := by
          have hi : ρ'.inv ▷ S₂ ≫ ρ'.hom ▷ S₂ = 𝟙 _ := by rw [inv_hom_whiskerRight]
          calc _ = 𝟙 (G₂ ≫ R₂) ⊗≫ G₂ ◁ ρ'.hom ⊗≫ a₃ₛ.hom ▷ g ⊗≫ a₃ ◁ β₃.hom ⊗≫ (a₃ ≫ g) ◁ TL.hom ⊗≫
                𝟙 ((a₃ ≫ g) ≫ S₂) ≫ 𝟙 ((a₃ ≫ g) ≫ S₂) := by
                bicategory
            _ = 𝟙 (G₂ ≫ R₂) ⊗≫ G₂ ◁ ρ'.hom ⊗≫ a₃ₛ.hom ▷ g ⊗≫ a₃ ◁ β₃.hom ⊗≫ (a₃ ≫ g) ◁ TL.hom ⊗≫
                𝟙 ((a₃ ≫ g) ≫ S₂) ≫ (ρ'.inv ▷ S₂ ≫ ρ'.hom ▷ S₂) := by
                rw [hi]
            _ = _ := by
                bicategory
      _ = 𝟙 (G₂ ≫ R₂) ⊗≫ G₂ ◁ ρ'.hom ⊗≫ (a₃ₛ.hom ≫ a₃ₛ.inv) ▷ g ⊗≫ G₂ ◁ ρ'.inv ⊗≫ β₂.hom ≫ ρ'.hom ▷ S₂ := by
          rw [← hTL, hk]
          bicategory
      _ = 𝟙 (G₂ ≫ R₂) ⊗≫ G₂ ◁ (ρ'.hom ≫ ρ'.inv) ⊗≫ β₂.hom ≫ ρ'.hom ▷ S₂ := by
          rw [hc]
          bicategory
      _ = _ := by
          rw [Iso.hom_inv_id]
          bicategory
  · -- the right side, associators explicit
    simp only [crossKRw, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      bicategoricalIsoComp]
    bicategory

end

end Cattrace
