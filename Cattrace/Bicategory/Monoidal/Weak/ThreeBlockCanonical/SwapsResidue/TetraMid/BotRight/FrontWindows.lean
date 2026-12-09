import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The residue (Σ), middle tetrahedron T3, region BOT-BR: the two windows of FRONT on abstract letters

DAG node `lem_three_block_swaps_residue_tetra_mid` (region S5 of the residue (Σ) `threeBlockSwapsResidue_weak` of
`lem_three_block_cyclic_shift_compat_weak`), region BOT-BR, part `TetraMid/BotRight/FrontWindows`: G2 hand sg, 2026-12-02; plan
`lean/.sandbox/G2/swaps_residue_sg/EXEC_PLAN.md` §13, §14. Source: Campbell–Ponto, proof of Proposition 6.11, Figure 6.14
(`literature/iterated_traces-src/iterated_traces.tex` l. 1111).

Two statements about pastings in an arbitrary bicategory, with the 1-cells of (Σ) replaced by letters, so that every exchange of two
2-cells is stated on the two cells alone and no coherence step sees a word of (Σ):

* `swapsResidue_tetraMid_botRight_prism_pasting` — prism 1: the pentagon `π(Z, X', Bx, Y)` and a zigzag carried across the braiding of `Z'`;
* `swapsResidue_tetraMid_botRight_faceWindow_pasting` — the window of face 1 (strands `Z' Z X' Bx Y`).

The proofs are generated (`gen_front.py`, `absgen.py` in the sandbox of the hand): each step regroups the composite so that two cells at
disjoint places, or the left side of a hypothesis, stand alone (`bicategory`), then rewrites (`whisker_exchange`, the hypothesis,
`Iso.hom_inv_id`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.BraidedMonoidalBicategory

/-- Prism 1 of region BR on abstract letters: a 2-cell `e : t₁ ⊙ t₂ ≅ s₁ ⊙ s₂ ⊙ s₃` and a zigzag carried across a braiding. In the words of
(Σ): `s₅ = b_{Bz⊗V,Z'}`, `u₁`, `u₂`, `u₅`, `zd`, `zg`, `zx` are `U_{Z'} ⊗ −` of `a•_{Bz,Bx,Y}`, `a_{Bz,Bx,Y}`, `f₂ ⊗ U_Y`, `a_{Z,D,Y}`, `U_Z ⊗ g`,
`a_{Z,X',V}`; `w₁`, `wp`, `w₂`, `dz`, `gz`, `xz` are `− ⊗ U_{Z'}` of the same; `bp`, `c₈`, `β₂`, `β₁` braidings with `Z'`; `υ` the whiskered unit behind
the braiding, `ε₁` the whiskered counit in front of it, `πL = U_{Z'} ⊗ π⁻¹`, `p₈ = π ⊗ U_{Z'}`; `Tp`, `ξ₂`, `νa`, `L₃`, `κ₁`, `κ₂`, `κ₃` cells that carry a
1-cell back across the braiding (`Tp` the one at the composite `a•_{Bz,Bx,Y} ⊙ (f₂ ⊗ U_Y)` between its tensorators). Given the composition axiom
of the braiding for `Tp` (`hT`), the 2-naturality of the braiding at `π` (`hI`) and at the unit (`hU`), the cells on the left are `L₃`. Proof:
`Tp` splits (`hT`); `πL` passes the first half (exchange); `hI` turns `πL`, the second half, `ξ₂`, `νa`, `p₈` into `κ₃` and `L₃`; the counit
`ε₁` passes `L₃` (exchange); `υ`, `κ₁`, `κ₃`, `ε₁` cancel (`hU`). -/
theorem swapsResidue_tetraMid_botRight_prism_pasting
    {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ : C}
    {s₅ : o₁ ⟶ o₂} {zx : o₂ ⟶ o₃} {u₁ : o₂ ⟶ o₄} {u₂ : o₄ ⟶ o₂} {u₅ : o₄ ⟶ o₅} {zd : o₅ ⟶ o₆} {zg : o₆ ⟶ o₃} {w₁ : o₁ ⟶ o₇} {w₂ : o₇ ⟶ o₈} {c₈ : o₈ ⟶ o₅}
          {dz : o₈ ⟶ o₉} {β₂ : o₉ ⟶ o₆} {gz : o₉ ⟶ o₁₀} {β₁ : o₁₀ ⟶ o₃} {wp : o₇ ⟶ o₁} {xz : o₁ ⟶ o₁₀} {bp : o₇ ⟶ o₄}
    (υ : 𝟙 o₂ ⟶ u₁ ≫ u₂) (πL : u₂ ≫ zx ⟶ u₅ ≫ zd ≫ zg) (Tp : s₅ ≫ u₁ ≫ u₅ ⟶ w₁ ≫ w₂ ≫ c₈) (ξ₂ : c₈ ≫ zd ⟶ dz ≫ β₂) (νa : β₂ ≫ zg ⟶ gz ≫ β₁) (p₈ : w₂
          ≫ dz ≫ gz ⟶ wp ≫ xz) (ε₁ : w₁ ≫ wp ⟶ 𝟙 o₁) (L₃ : s₅ ≫ zx ⟶ xz ≫ β₁) (κ₁ : s₅ ≫ u₁ ⟶ w₁ ≫ bp) (κ₂ : bp ≫ u₅ ⟶ w₂ ≫ c₈) (κ₃ : bp ≫ u₂ ⟶ wp
          ≫ s₅)
    (hT : 𝟙 (s₅ ≫ u₁ ≫ u₅) ⊗≫ Tp ⊗≫ 𝟙 (w₁ ≫ w₂ ≫ c₈) = 𝟙 (s₅ ≫ u₁ ≫ u₅) ⊗≫ κ₁ ▷ u₅ ⊗≫ w₁ ◁ κ₂ ⊗≫ 𝟙 (w₁ ≫ w₂ ≫ c₈))
    (hI : 𝟙 (bp ≫ u₂ ≫ zx) ⊗≫ bp ◁ πL ⊗≫ κ₂ ▷ (zd ≫ zg) ⊗≫ w₂ ◁ (ξ₂ ▷ zg) ⊗≫ (w₂ ≫ dz) ◁ νa ⊗≫ p₈ ▷ β₁ ⊗≫ 𝟙 (wp ≫ xz ≫ β₁) = 𝟙 (bp ≫ u₂ ≫ zx) ⊗≫ κ₃ ▷ zx
          ⊗≫ wp ◁ L₃ ⊗≫ 𝟙 (wp ≫ xz ≫ β₁))
    (hU : 𝟙 (s₅) ⊗≫ s₅ ◁ υ ⊗≫ κ₁ ▷ u₂ ⊗≫ w₁ ◁ κ₃ ⊗≫ ε₁ ▷ s₅ ⊗≫ 𝟙 (s₅) = 𝟙 (s₅)) :
    𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ (s₅ ≫ u₁) ◁ πL ⊗≫ Tp ▷ (zd ≫ zg) ⊗≫ (w₁ ≫ w₂) ◁ (ξ₂ ▷ zg) ⊗≫ (w₁ ≫ w₂ ≫ dz) ◁ νa ⊗≫ w₁ ◁ (p₈ ▷ β₁) ⊗≫ ε₁ ▷ (xz
          ≫ β₁) ⊗≫ 𝟙 (xz ≫ β₁) =
      𝟙 (s₅ ≫ zx) ⊗≫ L₃ ⊗≫ 𝟙 (xz ≫ β₁) := by
  calc 𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ (s₅ ≫ u₁) ◁ πL ⊗≫ Tp ▷ (zd ≫ zg) ⊗≫ (w₁ ≫ w₂) ◁ (ξ₂ ▷ zg) ⊗≫ (w₁ ≫ w₂ ≫ dz) ◁ νa ⊗≫ w₁ ◁ (p₈ ▷ β₁) ⊗≫ ε₁ ▷
        (xz ≫ β₁) ⊗≫ 𝟙 (xz ≫ β₁)
      = 𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ (s₅ ≫ u₁) ◁ πL ⊗≫ Tp ▷ (zd ≫ zg) ⊗≫ (w₁ ≫ w₂) ◁ (ξ₂ ▷ zg) ⊗≫ (w₁ ≫ w₂ ≫ dz) ◁ νa ⊗≫ w₁ ◁ (p₈ ▷ β₁) ⊗≫ ε₁ ▷
            (xz ≫ β₁) ⊗≫ 𝟙 (xz ≫ β₁) := rfl
    _ = 𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ (s₅ ≫ u₁) ◁ πL ⊗≫ ((𝟙 (s₅ ≫ u₁ ≫ u₅) ⊗≫ Tp ⊗≫ 𝟙 (w₁ ≫ w₂ ≫ c₈)) ▷ (zd ≫ zg)) ⊗≫ (w₁ ≫ w₂) ◁ (ξ₂ ▷ zg) ⊗≫
          (w₁ ≫ w₂ ≫ dz) ◁ νa ⊗≫ w₁ ◁ (p₈ ▷ β₁) ⊗≫ ε₁ ▷ (xz ≫ β₁) ⊗≫ 𝟙 (xz ≫ β₁) := by bicategory
    _ = 𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ (s₅ ≫ u₁) ◁ πL ⊗≫ ((𝟙 (s₅ ≫ u₁ ≫ u₅) ⊗≫ κ₁ ▷ u₅ ⊗≫ w₁ ◁ κ₂ ⊗≫ 𝟙 (w₁ ≫ w₂ ≫ c₈)) ▷ (zd ≫ zg)) ⊗≫ (w₁ ≫ w₂) ◁
          (ξ₂ ▷ zg) ⊗≫ (w₁ ≫ w₂ ≫ dz) ◁ νa ⊗≫ w₁ ◁ (p₈ ▷ β₁) ⊗≫ ε₁ ▷ (xz ≫ β₁) ⊗≫ 𝟙 (xz ≫ β₁) := by rw [hT]
    _ = 𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ (((s₅ ≫ u₁) ◁ (πL) ≫ (κ₁) ▷ (u₅ ≫ zd ≫ zg))) ⊗≫ w₁ ◁ (κ₂ ▷ (zd ≫ zg)) ⊗≫ (w₁ ≫ w₂) ◁ (ξ₂ ▷ zg) ⊗≫ (w₁ ≫ w₂
          ≫ dz) ◁ νa ⊗≫ w₁ ◁ (p₈ ▷ β₁) ⊗≫ ε₁ ▷ (xz ≫ β₁) ⊗≫ 𝟙 (xz ≫ β₁) := by bicategory
    _ = 𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ (((κ₁) ▷ (u₂ ≫ zx) ≫ (w₁ ≫ bp) ◁ (πL))) ⊗≫ w₁ ◁ (κ₂ ▷ (zd ≫ zg)) ⊗≫ (w₁ ≫ w₂) ◁ (ξ₂ ▷ zg) ⊗≫ (w₁ ≫ w₂ ≫ dz) ◁ νa
          ⊗≫ w₁ ◁ (p₈ ▷ β₁) ⊗≫ ε₁ ▷ (xz ≫ β₁) ⊗≫ 𝟙 (xz ≫ β₁) := by rw [whisker_exchange]
    _ = 𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ κ₁ ▷ (u₂ ≫ zx) ⊗≫ (w₁ ◁ (𝟙 (bp ≫ u₂ ≫ zx) ⊗≫ bp ◁ πL ⊗≫ κ₂ ▷ (zd ≫ zg) ⊗≫ w₂ ◁ (ξ₂ ▷ zg) ⊗≫ (w₂ ≫ dz) ◁ νa
          ⊗≫ p₈ ▷ β₁ ⊗≫ 𝟙 (wp ≫ xz ≫ β₁))) ⊗≫ ε₁ ▷ (xz ≫ β₁) ⊗≫ 𝟙 (xz ≫ β₁) := by bicategory
    _ = 𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ κ₁ ▷ (u₂ ≫ zx) ⊗≫ (w₁ ◁ (𝟙 (bp ≫ u₂ ≫ zx) ⊗≫ κ₃ ▷ zx ⊗≫ wp ◁ L₃ ⊗≫ 𝟙 (wp ≫ xz ≫ β₁))) ⊗≫ ε₁ ▷ (xz ≫ β₁) ⊗≫ 𝟙
          (xz ≫ β₁) := by rw [hI]
    _ = 𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ κ₁ ▷ (u₂ ≫ zx) ⊗≫ w₁ ◁ (κ₃ ▷ zx) ⊗≫ (((w₁ ≫ wp) ◁ (L₃) ≫ (ε₁) ▷ (xz ≫ β₁))) ⊗≫ 𝟙 (xz ≫ β₁) := by bicategory
    _ = 𝟙 (s₅ ≫ zx) ⊗≫ s₅ ◁ (υ ▷ zx) ⊗≫ κ₁ ▷ (u₂ ≫ zx) ⊗≫ w₁ ◁ (κ₃ ▷ zx) ⊗≫ (((ε₁) ▷ (s₅ ≫ zx) ≫ (𝟙 o₁) ◁ (L₃))) ⊗≫ 𝟙 (xz ≫ β₁) := by rw [whisker_exchange]
    _ = 𝟙 (s₅ ≫ zx) ⊗≫ ((𝟙 (s₅) ⊗≫ s₅ ◁ υ ⊗≫ κ₁ ▷ u₂ ⊗≫ w₁ ◁ κ₃ ⊗≫ ε₁ ▷ s₅ ⊗≫ 𝟙 (s₅)) ▷ zx) ⊗≫ L₃ ⊗≫ 𝟙 (xz ≫ β₁) := by bicategory
    _ = 𝟙 (s₅ ≫ zx) ⊗≫ ((𝟙 (s₅)) ▷ zx) ⊗≫ L₃ ⊗≫ 𝟙 (xz ≫ β₁) := by rw [hU]
    _ = 𝟙 (s₅ ≫ zx) ⊗≫ L₃ ⊗≫ 𝟙 (xz ≫ β₁) := by bicategory

/-- The face window of region BR-FRONT on abstract letters (strands `Z' Z X' Bx Y`, between the braidings of `Z'` and of `Ez`). In the words of
(Σ): `SS = a•_{Z',Bz,V} ⊙ (a•_{Z',Z,X'} ⊗ U_V) ⊙ a_{Ez,X',V}`, `bE = b_{Ez,X'⊗V}`; `υ`, `E₃⁻¹` the two zigzags of the frame iso `F`, `μ` the middle cell
of the right link, `φ₅` the cell of `b` at `(U_{Ez}, g)`, `φ₆` the naturality of `a•` at `(U_{Z'}, f₂, U_Y)`, `ξ₁ = pentagonCell Z' Z D Y`, `qi` a unit
constraint of `⊗`, `νc`, `νb` the pseudonaturality cells of `b_{Ez,·}` and of `a•_{Z',Z,·}` at `g`, inverted; `L₂ = pentagonCell Z' Z X' V`,
`πL = U_{Z'} ⊗ π(Z,X',Bx,Y)⁻¹`. Given `hA` (the cells of `b` at `(U_{Ez}, g)` and at `(U_{Z'} ⊗ U_Z, g)` differ by unit constraints: `ti`), `hM`
(the naturality of `a•` at `f₂` is the mate of the naturality `AN` of `a`: unit `η₁`, counit `E₃`) and `hF` (face 1 of the associahedron in
its window), the nine cells on the left are `L₂`, the zigzag `υ` and `πL`. Proof: `φ₅` passes `φ₆`, `ξ₁` (exchanges) and meets `qi`, `νc`
(`hA`); `φ₆` is expanded (`hM`); `ξ₁`, `ti`, `νb` pass `AN`, `E₃` (exchanges); face 1 (`hF`); `AN⁻¹ ; AN` cancels; `E₃⁻¹` passes `L₂`, `πL`
(exchanges) and cancels `E₃`; `υ` passes `L₂` (exchange). -/
theorem swapsResidue_tetraMid_botRight_faceWindow_pasting
    {C : Type u} [Bicategory.{w, v} C] {o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ o₁₂ : C}
    {SS : o₁ ⟶ o₂} {bE : o₂ ⟶ o₃} {u₁ : o₁ ⟶ o₄} {u₂ : o₄ ⟶ o₁} {u₃ : o₄ ⟶ o₅} {u₄ : o₅ ⟶ o₄} {m₁ : o₅ ⟶ o₆} {c₁₀ : o₆ ⟶ o₇} {c₁₁ : o₇ ⟶ o₈} {m₄ : o₈ ⟶ o₂}
          {c₁₂ : o₈ ⟶ o₉} {c₁₃ : o₉ ⟶ o₃} {u₅ : o₄ ⟶ o₁₀} {c₉ : o₁₀ ⟶ o₆} {zd : o₁₀ ⟶ o₁₁} {ai : o₁₁ ⟶ o₈} {cp : o₉ ⟶ o₃} {eg : o₈ ⟶ o₂} {zg : o₁₁ ⟶ o₁₂}
          {aj : o₁₂ ⟶ o₂} {zx : o₁ ⟶ o₁₂} {a₁ : o₆ ⟶ o₁₀}
    (υ : 𝟙 o₁ ⟶ u₁ ≫ u₂) (E₃ : u₃ ≫ u₄ ≅ 𝟙 o₄) (μ : u₄ ≫ u₂ ≫ SS ⟶ m₁ ≫ c₁₀ ≫ c₁₁ ≫ m₄) (φ₅ : m₄ ≫ bE ⟶ c₁₂ ≫ c₁₃) (φ₆ : u₃ ≫ m₁ ⟶ u₅ ≫ c₉) (ξ₁ : c₉
          ≫ c₁₀ ≫ c₁₁ ⟶ zd ≫ ai) (qi : c₁₃ ⟶ cp) (νc : c₁₂ ≫ cp ⟶ eg ≫ bE) (νb : ai ≫ eg ⟶ zg ≫ aj) (L₂ : SS ⟶ zx ≫ aj) (πL : u₂ ≫ zx ⟶ u₅ ≫ zd ≫ zg)
          (ti : m₄ ⟶ eg) (η₁ : 𝟙 o₆ ⟶ a₁ ≫ c₉) (AN : m₁ ≫ a₁ ≅ u₄ ≫ u₅)
    (hA : 𝟙 (m₄ ≫ bE) ⊗≫ φ₅ ⊗≫ c₁₂ ◁ qi ⊗≫ νc ⊗≫ 𝟙 (eg ≫ bE) = 𝟙 (m₄ ≫ bE) ⊗≫ ti ▷ bE ⊗≫ 𝟙 (eg ≫ bE))
    (hM : 𝟙 (u₃ ≫ m₁) ⊗≫ φ₆ ⊗≫ 𝟙 (u₅ ≫ c₉) = 𝟙 (u₃ ≫ m₁) ⊗≫ (u₃ ≫ m₁) ◁ η₁ ⊗≫ u₃ ◁ (AN.hom ▷ c₉) ⊗≫ E₃.hom ▷ (u₅ ≫ c₉) ⊗≫ 𝟙 (u₅ ≫ c₉))
    (hF : 𝟙 (u₄ ≫ u₂ ≫ SS) ⊗≫ μ ⊗≫ m₁ ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄)) ⊗≫ (m₁ ≫ a₁) ◁ (ξ₁ ▷ m₄) ⊗≫ (m₁ ≫ a₁ ≫ zd ≫ ai) ◁ ti ⊗≫ (m₁ ≫ a₁ ≫ zd) ◁ νb ⊗≫ 𝟙
          (m₁ ≫ a₁ ≫ zd ≫ zg ≫ aj) = 𝟙 (u₄ ≫ u₂ ≫ SS) ⊗≫ (u₄ ≫ u₂) ◁ L₂ ⊗≫ u₄ ◁ (πL ▷ aj) ⊗≫ AN.inv ▷ (zd ≫ zg ≫ aj) ⊗≫ 𝟙 (m₁ ≫ a₁ ≫ zd ≫ zg ≫ aj)) :
    𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁ ≫ c₁₀ ≫ c₁₁) ◁ φ₅ ⊗≫ u₁ ◁ (φ₆ ▷ (c₁₀ ≫ c₁₁
          ≫ c₁₂ ≫ c₁₃)) ⊗≫ (u₁ ≫ u₅) ◁ (ξ₁ ▷ (c₁₂ ≫ c₁₃)) ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai ≫ c₁₂) ◁ qi ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai) ◁ νc ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE)
          ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) =
      𝟙 (SS ≫ bE) ⊗≫ L₂ ▷ bE ⊗≫ υ ▷ (zx ≫ aj ≫ bE) ⊗≫ u₁ ◁ (πL ▷ (aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by
  calc 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁ ≫ c₁₀ ≫ c₁₁) ◁ φ₅ ⊗≫ u₁ ◁ (φ₆ ▷
        (c₁₀ ≫ c₁₁ ≫ c₁₂ ≫ c₁₃)) ⊗≫ (u₁ ≫ u₅) ◁ (ξ₁ ▷ (c₁₂ ≫ c₁₃)) ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai ≫ c₁₂) ◁ qi ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai) ◁ νc ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁
        (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE)
      = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁ ≫ c₁₀ ≫ c₁₁) ◁ φ₅ ⊗≫ u₁ ◁ (φ₆ ▷
            (c₁₀ ≫ c₁₁ ≫ c₁₂ ≫ c₁₃)) ⊗≫ (u₁ ≫ u₅) ◁ (ξ₁ ▷ (c₁₂ ≫ c₁₃)) ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai ≫ c₁₂) ◁ qi ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai) ◁ νc ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁
            (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := rfl
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ◁ (((u₃ ≫ m₁) ≫ (c₁₀ ≫ c₁₁)) ◁ (φ₅) ≫ (φ₆ ▷
          (c₁₀ ≫ c₁₁)) ▷ (c₁₂ ≫ c₁₃))) ⊗≫ (u₁ ≫ u₅) ◁ (ξ₁ ▷ (c₁₂ ≫ c₁₃)) ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai ≫ c₁₂) ◁ qi ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai) ◁ νc ⊗≫ (u₁ ≫ u₅
          ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ◁ ((φ₆ ▷ (c₁₀ ≫ c₁₁)) ▷ (m₄ ≫ bE) ≫ ((u₅ ≫ c₉)
          ≫ (c₁₀ ≫ c₁₁)) ◁ (φ₅))) ⊗≫ (u₁ ≫ u₅) ◁ (ξ₁ ▷ (c₁₂ ≫ c₁₃)) ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai ≫ c₁₂) ◁ qi ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai) ◁ νc ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁
          (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [whisker_exchange]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ u₁ ◁ (φ₆ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫ ((u₁ ≫ u₅) ◁
          ((c₉ ≫ c₁₀ ≫ c₁₁) ◁ (φ₅) ≫ (ξ₁) ▷ (c₁₂ ≫ c₁₃))) ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai ≫ c₁₂) ◁ qi ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai) ◁ νc ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE)
          ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ u₁ ◁ (φ₆ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫ ((u₁ ≫ u₅) ◁
          ((ξ₁) ▷ (m₄ ≫ bE) ≫ (zd ≫ ai) ◁ (φ₅))) ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai ≫ c₁₂) ◁ qi ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai) ◁ νc ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙
          (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [whisker_exchange]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ u₁ ◁ (φ₆ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫ (u₁ ≫ u₅) ◁
          (ξ₁ ▷ (m₄ ≫ bE)) ⊗≫ ((u₁ ≫ u₅ ≫ zd ≫ ai) ◁ (𝟙 (m₄ ≫ bE) ⊗≫ φ₅ ⊗≫ c₁₂ ◁ qi ⊗≫ νc ⊗≫ 𝟙 (eg ≫ bE))) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁
          ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ u₁ ◁ (φ₆ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫ (u₁ ≫ u₅) ◁
          (ξ₁ ▷ (m₄ ≫ bE)) ⊗≫ ((u₁ ≫ u₅ ≫ zd ≫ ai) ◁ (𝟙 (m₄ ≫ bE) ⊗≫ ti ▷ bE ⊗≫ 𝟙 (eg ≫ bE))) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg
          ≫ aj ≫ bE) := by rw [hA]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ◁ ((𝟙 (u₃ ≫ m₁) ⊗≫ φ₆ ⊗≫ 𝟙 (u₅ ≫ c₉)) ▷ (c₁₀
          ≫ c₁₁ ≫ m₄ ≫ bE))) ⊗≫ (u₁ ≫ u₅) ◁ (ξ₁ ▷ (m₄ ≫ bE)) ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai) ◁ (ti ▷ bE) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg
          ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ◁ ((𝟙 (u₃ ≫ m₁) ⊗≫ (u₃ ≫ m₁) ◁ η₁ ⊗≫ u₃ ◁
          (AN.hom ▷ c₉) ⊗≫ E₃.hom ▷ (u₅ ≫ c₉) ⊗≫ 𝟙 (u₅ ≫ c₉)) ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE))) ⊗≫ (u₁ ≫ u₅) ◁ (ξ₁ ▷ (m₄ ≫ bE)) ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai) ◁
          (ti ▷ bE) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [hM]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁) ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫
          (u₁ ≫ u₃) ◁ (AN.hom ▷ (c₉ ≫ c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫ (u₁ ◁ (((E₃.hom ▷ u₅) ▷ (c₉ ≫ c₁₀ ≫ c₁₁) ≫ ((𝟙 o₄) ≫ u₅) ◁ (ξ₁)) ▷ (m₄ ≫ bE))) ⊗≫
          (u₁ ≫ u₅ ≫ zd ≫ ai) ◁ (ti ▷ bE) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁) ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫
          (u₁ ≫ u₃) ◁ (AN.hom ▷ (c₉ ≫ c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫ (u₁ ◁ ((((u₃ ≫ u₄) ≫ u₅) ◁ (ξ₁) ≫ (E₃.hom ▷ u₅) ▷ (zd ≫ ai)) ▷ (m₄ ≫ bE))) ⊗≫ (u₁ ≫ u₅
          ≫ zd ≫ ai) ◁ (ti ▷ bE) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁) ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫
          ((u₁ ≫ u₃) ◁ (((AN.hom) ▷ (c₉ ≫ c₁₀ ≫ c₁₁) ≫ (u₄ ≫ u₅) ◁ (ξ₁)) ▷ (m₄ ≫ bE))) ⊗≫ u₁ ◁ (E₃.hom ▷ (u₅ ≫ zd ≫ ai ≫ m₄ ≫ bE)) ⊗≫ (u₁ ≫ u₅ ≫ zd
          ≫ ai) ◁ (ti ▷ bE) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁) ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫
          ((u₁ ≫ u₃) ◁ (((m₁ ≫ a₁) ◁ (ξ₁) ≫ (AN.hom) ▷ (zd ≫ ai)) ▷ (m₄ ≫ bE))) ⊗≫ u₁ ◁ (E₃.hom ▷ (u₅ ≫ zd ≫ ai ≫ m₄ ≫ bE)) ⊗≫ (u₁ ≫ u₅ ≫ zd ≫ ai) ◁
          (ti ▷ bE) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁) ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫
          (u₁ ≫ u₃ ≫ m₁ ≫ a₁) ◁ (ξ₁ ▷ (m₄ ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (AN.hom ▷ (zd ≫ ai ≫ m₄ ≫ bE)) ⊗≫ (u₁ ◁ (((E₃.hom ▷ (u₅ ≫ zd ≫ ai)) ▷ (m₄) ≫ ((𝟙 o₄)
          ≫ (u₅ ≫ zd ≫ ai)) ◁ (ti)) ▷ bE)) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁) ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫
          (u₁ ≫ u₃ ≫ m₁ ≫ a₁) ◁ (ξ₁ ▷ (m₄ ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (AN.hom ▷ (zd ≫ ai ≫ m₄ ≫ bE)) ⊗≫ (u₁ ◁ ((((u₃ ≫ u₄) ≫ (u₅ ≫ zd ≫ ai)) ◁ (ti) ≫
          (E₃.hom ▷ (u₅ ≫ zd ≫ ai)) ▷ (eg)) ▷ bE)) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁) ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫
          (u₁ ≫ u₃ ≫ m₁ ≫ a₁) ◁ (ξ₁ ▷ (m₄ ≫ bE)) ⊗≫ ((u₁ ≫ u₃) ◁ (((AN.hom ▷ (zd ≫ ai)) ▷ (m₄) ≫ ((u₄ ≫ u₅) ≫ (zd ≫ ai)) ◁ (ti)) ▷ bE)) ⊗≫ u₁ ◁
          (E₃.hom ▷ (u₅ ≫ zd ≫ ai ≫ eg ≫ bE)) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁) ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫
          (u₁ ≫ u₃ ≫ m₁ ≫ a₁) ◁ (ξ₁ ▷ (m₄ ≫ bE)) ⊗≫ ((u₁ ≫ u₃) ◁ ((((m₁ ≫ a₁) ≫ (zd ≫ ai)) ◁ (ti) ≫ (AN.hom ▷ (zd ≫ ai)) ▷ (eg)) ▷ bE)) ⊗≫ u₁ ◁
          (E₃.hom ▷ (u₅ ≫ zd ≫ ai ≫ eg ≫ bE)) ⊗≫ (u₁ ≫ u₅ ≫ zd) ◁ (νb ▷ bE) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁) ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫
          (u₁ ≫ u₃ ≫ m₁ ≫ a₁) ◁ (ξ₁ ▷ (m₄ ≫ bE)) ⊗≫ (u₁ ≫ u₃ ≫ m₁ ≫ a₁ ≫ zd ≫ ai) ◁ (ti ▷ bE) ⊗≫ (u₁ ≫ u₃) ◁ (AN.hom ▷ (zd ≫ ai ≫ eg ≫ bE)) ⊗≫ (u₁ ◁
          (((E₃.hom ▷ (u₅ ≫ zd)) ▷ (ai ≫ eg) ≫ ((𝟙 o₄) ≫ (u₅ ≫ zd)) ◁ (νb)) ▷ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁) ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫
          (u₁ ≫ u₃ ≫ m₁ ≫ a₁) ◁ (ξ₁ ▷ (m₄ ≫ bE)) ⊗≫ (u₁ ≫ u₃ ≫ m₁ ≫ a₁ ≫ zd ≫ ai) ◁ (ti ▷ bE) ⊗≫ (u₁ ≫ u₃) ◁ (AN.hom ▷ (zd ≫ ai ≫ eg ≫ bE)) ⊗≫ (u₁ ◁
          ((((u₃ ≫ u₄) ≫ (u₅ ≫ zd)) ◁ (νb) ≫ (E₃.hom ▷ (u₅ ≫ zd)) ▷ (zg ≫ aj)) ▷ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁) ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫
          (u₁ ≫ u₃ ≫ m₁ ≫ a₁) ◁ (ξ₁ ▷ (m₄ ≫ bE)) ⊗≫ (u₁ ≫ u₃ ≫ m₁ ≫ a₁ ≫ zd ≫ ai) ◁ (ti ▷ bE) ⊗≫ ((u₁ ≫ u₃) ◁ (((AN.hom ▷ zd) ▷ (ai ≫ eg) ≫ ((u₄ ≫ u₅)
          ≫ zd) ◁ (νb)) ▷ bE)) ⊗≫ u₁ ◁ (E₃.hom ▷ (u₅ ≫ zd ≫ zg ≫ aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (μ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ m₁) ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄ ≫ bE)) ⊗≫
          (u₁ ≫ u₃ ≫ m₁ ≫ a₁) ◁ (ξ₁ ▷ (m₄ ≫ bE)) ⊗≫ (u₁ ≫ u₃ ≫ m₁ ≫ a₁ ≫ zd ≫ ai) ◁ (ti ▷ bE) ⊗≫ ((u₁ ≫ u₃) ◁ ((((m₁ ≫ a₁) ≫ zd) ◁ (νb) ≫ (AN.hom ▷ zd) ▷
          (zg ≫ aj)) ▷ bE)) ⊗≫ u₁ ◁ (E₃.hom ▷ (u₅ ≫ zd ≫ zg ≫ aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ ((u₁ ≫ u₃) ◁ ((𝟙 (u₄ ≫ u₂ ≫ SS) ⊗≫ μ ⊗≫ m₁ ◁ (η₁ ▷ (c₁₀ ≫ c₁₁ ≫ m₄)) ⊗≫
          (m₁ ≫ a₁) ◁ (ξ₁ ▷ m₄) ⊗≫ (m₁ ≫ a₁ ≫ zd ≫ ai) ◁ ti ⊗≫ (m₁ ≫ a₁ ≫ zd) ◁ νb ⊗≫ 𝟙 (m₁ ≫ a₁ ≫ zd ≫ zg ≫ aj)) ▷ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (AN.hom ▷
          (zd ≫ zg ≫ aj ≫ bE)) ⊗≫ u₁ ◁ (E₃.hom ▷ (u₅ ≫ zd ≫ zg ≫ aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ ((u₁ ≫ u₃) ◁ ((𝟙 (u₄ ≫ u₂ ≫ SS) ⊗≫ (u₄ ≫ u₂) ◁ L₂ ⊗≫ u₄ ◁ (πL ▷ aj) ⊗≫ AN.inv ▷
          (zd ≫ zg ≫ aj) ⊗≫ 𝟙 (m₁ ≫ a₁ ≫ zd ≫ zg ≫ aj)) ▷ bE)) ⊗≫ (u₁ ≫ u₃) ◁ (AN.hom ▷ (zd ≫ zg ≫ aj ≫ bE)) ⊗≫ u₁ ◁ (E₃.hom ▷ (u₅ ≫ zd ≫ zg ≫ aj
          ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [hF]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃ ≫ u₄ ≫ u₂) ◁ (L₂ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ u₄) ◁ (πL ▷ (aj ≫ bE)) ⊗≫
          ((u₁ ≫ u₃) ◁ ((AN.inv ≫ AN.hom) ▷ (zd ≫ zg ≫ aj ≫ bE))) ⊗≫ u₁ ◁ (E₃.hom ▷ (u₅ ≫ zd ≫ zg ≫ aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ u₁ ◁ (E₃.inv ▷ (u₂ ≫ SS ≫ bE)) ⊗≫ (u₁ ≫ u₃ ≫ u₄ ≫ u₂) ◁ (L₂ ▷ bE) ⊗≫ (u₁ ≫ u₃ ≫ u₄) ◁ (πL ▷ (aj ≫ bE)) ⊗≫
          ((u₁ ≫ u₃) ◁ (𝟙 (u₄ ≫ u₅) ▷ (zd ≫ zg ≫ aj ≫ bE))) ⊗≫ u₁ ◁ (E₃.hom ▷ (u₅ ≫ zd ≫ zg ≫ aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ (u₁ ◁ (((E₃.inv ▷ u₂) ▷ (SS) ≫ ((u₃ ≫ u₄) ≫ u₂) ◁ (L₂)) ▷ bE)) ⊗≫ (u₁ ≫ u₃ ≫ u₄) ◁ (πL ▷ (aj ≫ bE)) ⊗≫ u₁ ◁
          (E₃.hom ▷ (u₅ ≫ zd ≫ zg ≫ aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ (u₁ ◁ ((((𝟙 o₄) ≫ u₂) ◁ (L₂) ≫ (E₃.inv ▷ u₂) ▷ (zx ≫ aj)) ▷ bE)) ⊗≫ (u₁ ≫ u₃ ≫ u₄) ◁ (πL ▷ (aj ≫ bE)) ⊗≫ u₁ ◁
          (E₃.hom ▷ (u₅ ≫ zd ≫ zg ≫ aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ (u₁ ≫ u₂) ◁ (L₂ ▷ bE) ⊗≫ (u₁ ◁ (((E₃.inv) ▷ (u₂ ≫ zx) ≫ (u₃ ≫ u₄) ◁ (πL)) ▷ (aj ≫ bE))) ⊗≫ u₁ ◁ (E₃.hom ▷
          (u₅ ≫ zd ≫ zg ≫ aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ (u₁ ≫ u₂) ◁ (L₂ ▷ bE) ⊗≫ (u₁ ◁ (((𝟙 o₄) ◁ (πL) ≫ (E₃.inv) ▷ (u₅ ≫ zd ≫ zg)) ▷ (aj ≫ bE))) ⊗≫ u₁ ◁ (E₃.hom ▷
          (u₅ ≫ zd ≫ zg ≫ aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ (u₁ ≫ u₂) ◁ (L₂ ▷ bE) ⊗≫ u₁ ◁ (πL ▷ (aj ≫ bE)) ⊗≫ (u₁ ◁ ((E₃.inv ≫ E₃.hom) ▷ (u₅ ≫ zd ≫ zg ≫ aj ≫ bE))) ⊗≫ 𝟙
          (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ υ ▷ (SS ≫ bE) ⊗≫ (u₁ ≫ u₂) ◁ (L₂ ▷ bE) ⊗≫ u₁ ◁ (πL ▷ (aj ≫ bE)) ⊗≫ (u₁ ◁ (𝟙 (𝟙 o₄) ▷ (u₅ ≫ zd ≫ zg ≫ aj ≫ bE))) ⊗≫ 𝟙 (u₁ ≫ u₅
          ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (SS ≫ bE) ⊗≫ ((((υ) ▷ (SS) ≫ (u₁ ≫ u₂) ◁ (L₂)) ▷ bE)) ⊗≫ u₁ ◁ (πL ▷ (aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory
    _ = 𝟙 (SS ≫ bE) ⊗≫ ((((𝟙 o₁) ◁ (L₂) ≫ (υ) ▷ (zx ≫ aj)) ▷ bE)) ⊗≫ u₁ ◁ (πL ▷ (aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by rw [← whisker_exchange]
    _ = 𝟙 (SS ≫ bE) ⊗≫ L₂ ▷ bE ⊗≫ υ ▷ (zx ≫ aj ≫ bE) ⊗≫ u₁ ◁ (πL ▷ (aj ≫ bE)) ⊗≫ 𝟙 (u₁ ≫ u₅ ≫ zd ≫ zg ≫ aj ≫ bE) := by bicategory

end Cattrace.BraidedMonoidalBicategory
