import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The top frame of the bottom square of the junction's head core, abstractly: two routes of cells on abstract letters agree

Two theorems over an ARBITRARY bicategory, proved, no `sorry`; Mathlib only, no monoidal structure (proved by SHEAF G2 hand tx for G4,
2026-12-02). One letter per 1-cell and per 2-cell; the facts of the monoidal bicategory enter as hypotheses, in their landed forms. The
only application is `jHeadBottomTopFrame` (`Cattrace.Paper.UmbraSquareBWeak.UBridge.JunctionHead.HeadCore.BottomSquare.TopFrame`). There `U_W` is the
identity 1-cell, `b` the braiding, `a`, `a•` the associator and its adjoint inverse, `ν` the syllepsis, `V = S ⊗ S'`, `W = R ⊗ R'`, and the
letters are (read off the types of the cells that the application passes):

`hB = U_{R'} ⊗ a•_{S,S',R}`, `bq = b_{R',V⊗R}`, `aV = a_{V,R,R'}`, `aV' = a•_{V,R,R'}`, `g = a_{S,S',W}`, `g' = a•_{S,S',W}`,
`pp = (U_S ⊗ a•_{S',R,R'}) ⊙ a•_{S,S'⊗R,R'}`, `c = a•_{S,S',R} ⊗ U_{R'}`, `c' = a_{S,S',R} ⊗ U_{R'}`, `qq = a_{S,S'⊗R,R'} ⊙ (U_S ⊗ a_{S',R,R'})`,
`c'' = U_{R'} ⊗ a_{S,S',R}`, `bq' = b_{R',S⊗(S'⊗R)}`; `h = a_{R',S,S'⊗R} ⊙ hB ⊙ bq`, `X = b_{V,W}`, `m = b_{V,R} ⊗ U_{R'}`,
`R2 = a_{R,V,R'} ⊙ (U_R ⊗ b_{V,R'}) ⊙ a•_{R,R',V}`, `k' = a•_{W,S,S'}`, `k = a_{W,S,S'}`, `pre = a_{R',S,S'⊗R} ⊙ bq'`,
`Pp = (a•_{S,S',R} ⊙ b_{V,R} ⊙ a•_{R,S,S'}) ⊗ U_{R'}`, `d' = a_{R,S,S'} ⊗ U_{R'}`, `CT = b_{R⊗V,R'} ⊙ a•_{R',R,V} ⊙ (b_{R',R} ⊗ U_V)`.

* `jHeadBottomTop_core_abs` — the letters in front of the opened crossing, `hB ⊙ bq ⊙ aV ⊙ aV'`. Cells: three units of adjoint equivalences, as
  isomorphisms, `ηg : 𝟙 ≅ g ⊙ g'`, `ηV : 𝟙 ≅ aV ⊙ aV'`, `ηc : 𝟙 ≅ c' ⊙ c` (`assocUnit S S' W`, `assocUnit V R R'`,
  `whiskerRightEquivUnit (assocUnit S S' R) R'`); `Q : pp ⊙ c ≅ g' ⊙ aV'` (the reversed pentagonator `pentRev S S' R R'`, re-bracketed);
  `Pn : aV ⊙ g ⟶ c' ⊙ qq` (the pentagonator `pentagonator S S' R R'`, inverted); `u : qq ⊙ pp ⟶ 𝟙` (the units of `U_S ⊗ a_{S',R,R'}` and of
  `a_{S,S'⊗R,R'}`, inverted); `Ni : bq ⊙ c' ⟶ c'' ⊙ bq'` (the pseudonaturality square of `b` at `(U_{R'}, a_{S,S',R})`, inverted);
  `κ : hB ⊙ c'' ⟶ 𝟙` (the counit of `a_{S,S',R}` under `U_{R'} ⊗ −`); `N' : hB ⊙ bq ⟶ bq' ⊙ c` (the pseudonaturality square of `b` at
  `(U_{R'}, a•_{S,S',R})`). Hypotheses: `hD` — `Q` is the de-mate of `Pn`: `(aV ⊙ g) ◁ Q`, then `ηg⁻¹`, then `ηV⁻¹`, equals `Pn ▷ (pp ⊙ c)`,
  then `u`, then `ηc⁻¹`; `hV` — `N'` is the vertical mate of the inverse square: `ηc`, then `Ni`, then `κ`, equals `N'`. Statement:
  inserting `g ⊙ g'` by `ηg` between `aV` and `aV'`, opening `g' ⊙ aV'` by `Q⁻¹` and `aV ⊙ g` by `Pn`, closing by `u`, `Ni`, `κ` is: closing
  `aV ⊙ aV'` by `ηV⁻¹`, then `N'`. Proof: `ηc⁻¹ ; ηc = 𝟙` is inserted, `hD` and `hV` are used once each, then `Q⁻¹ ; Q = 𝟙` and
  `ηg ; ηg⁻¹ = 𝟙`; no interchange.
* `jHeadBottomTop_frame_abs` — the whole word `h ⊙ aV ⊙ X`, in three zones. Cells: `H : X ⟶ aV' ⊙ m ⊙ R2` opens the last letter
  (`hexRVar₁ V R R'`); in front of it `η1 : 𝟙 ⟶ g ⊙ g'`, `Qi : g' ⊙ aV' ⟶ pp ⊙ c`, `FP : h ⊙ aV ⊙ g ⊙ pp ⟶ pre` on one side and
  `U : aV ⊙ aV' ⟶ 𝟙`, `N' : h ⟶ pre ⊙ c` on the other; `Θ : c ⊙ m ⟶ Pp ⊙ d'` joins the front zone to the middle letter (the counit of
  `a_{R,S,S'}` under `− ⊗ U_{R'}`, inverted, and a tensorator); behind, `T : R2 ⟶ CT` (`ν_{R,R'}⁻¹ ⊗ U_V`, the unit of `a_{R',R,V}`,
  `(hexSVar₁ R V R')⁻¹`) and a pair `εi : 𝟙 ⟶ k' ⊙ k`, `ε : k' ⊙ k ⟶ 𝟙` (the counit of `a_{W,S,S'}`, inverted and direct). Hypotheses:
  `hε : εi ; ε = 𝟙` and `hC`, the equality of the two front-zone composites (`η1`, `Qi`, `FP` against `U`, `N'`: the statement of
  `jHeadBottomTop_core_abs` in the application). Statement: the route `η1, εi, H, Qi, Θ, FP, ε, T` equals the route `H, T, U, N', Θ`. Proof:
  four interchanges (`whisker_exchange`) — the inserted pair `k' ⊙ k` past the cells in front of it, `Θ` past `FP`, `H` past `η1`, `T` past
  the cells in front of it —, `hε`, `hC`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace.BottomTopFrameAbstract

theorem jHeadBottomTop_core_abs {C : Type u} [Bicategory.{w, v} C] {b₁ b₂ b₃ b₄ b₆ b₈ : C}
    {hB : b₁ ⟶ b₂} {bq : b₂ ⟶ b₃} {aV : b₃ ⟶ b₄} {aV' : b₄ ⟶ b₃} {g : b₄ ⟶ b₆} {g' : b₆ ⟶ b₄} {pp : b₆ ⟶ b₈} {c : b₈ ⟶ b₃}
    {c' : b₃ ⟶ b₈} {qq : b₈ ⟶ b₆} {c'' : b₂ ⟶ b₁} {bq' : b₁ ⟶ b₈}
    (ηg : 𝟙 b₄ ≅ g ≫ g') (Q : pp ≫ c ≅ g' ≫ aV') (Pn : aV ≫ g ⟶ c' ≫ qq) (u : qq ≫ pp ⟶ 𝟙 b₈) (ηV : 𝟙 b₃ ≅ aV ≫ aV')
    (ηc : 𝟙 b₃ ≅ c' ≫ c) (Ni : bq ≫ c' ⟶ c'' ≫ bq') (κ : hB ≫ c'' ⟶ 𝟙 b₁) (N' : hB ≫ bq ⟶ bq' ≫ c)
    (hD : (𝟙 _ ⊗≫ (aV ≫ g) ◁ Q.hom ⊗≫ aV ◁ ηg.inv ▷ aV' ⊗≫ ηV.inv ⊗≫ 𝟙 _ : (aV ≫ g) ≫ pp ≫ c ⟶ 𝟙 b₃) =
      (𝟙 _ ⊗≫ Pn ▷ (pp ≫ c) ⊗≫ c' ◁ u ▷ c ⊗≫ ηc.inv ⊗≫ 𝟙 _ : (aV ≫ g) ≫ pp ≫ c ⟶ 𝟙 b₃))
    (hV : (𝟙 _ ⊗≫ (hB ≫ bq) ◁ ηc.hom ⊗≫ hB ◁ Ni ▷ c ⊗≫ κ ▷ (bq' ≫ c) ⊗≫ 𝟙 _ : hB ≫ bq ⟶ bq' ≫ c) = N') :
    (𝟙 _ ⊗≫ (hB ≫ bq ≫ aV) ◁ ηg.hom ▷ aV' ⊗≫ (hB ≫ bq ≫ aV ≫ g) ◁ Q.inv ⊗≫ (hB ≫ bq) ◁ Pn ▷ (pp ≫ c) ⊗≫
        (hB ≫ bq ≫ c') ◁ u ▷ c ⊗≫ hB ◁ Ni ▷ c ⊗≫ κ ▷ (bq' ≫ c) ⊗≫ 𝟙 _ : hB ≫ bq ≫ aV ≫ aV' ⟶ bq' ≫ c) =
      (𝟙 _ ⊗≫ (hB ≫ bq) ◁ ηV.inv ⊗≫ N' ⊗≫ 𝟙 _ : hB ≫ bq ≫ aV ≫ aV' ⟶ bq' ≫ c) := by
  calc
    (𝟙 _ ⊗≫ (hB ≫ bq ≫ aV) ◁ ηg.hom ▷ aV' ⊗≫ (hB ≫ bq ≫ aV ≫ g) ◁ Q.inv ⊗≫ (hB ≫ bq) ◁ Pn ▷ (pp ≫ c) ⊗≫
        (hB ≫ bq ≫ c') ◁ u ▷ c ⊗≫ hB ◁ Ni ▷ c ⊗≫ κ ▷ (bq' ≫ c) ⊗≫ 𝟙 _ : hB ≫ bq ≫ aV ≫ aV' ⟶ bq' ≫ c)
        = 𝟙 _ ⊗≫ (hB ≫ bq ≫ aV) ◁ ηg.hom ▷ aV' ⊗≫ (hB ≫ bq ≫ aV ≫ g) ◁ Q.inv ⊗≫ (hB ≫ bq) ◁ Pn ▷ (pp ≫ c) ⊗≫
            (hB ≫ bq ≫ c') ◁ u ▷ c ⊗≫ (hB ≫ bq) ◁ (ηc.inv ≫ ηc.hom) ⊗≫ hB ◁ Ni ▷ c ⊗≫ κ ▷ (bq' ≫ c) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (hB ≫ bq ≫ aV) ◁ ηg.hom ▷ aV' ⊗≫ (hB ≫ bq ≫ aV ≫ g) ◁ Q.inv ⊗≫
          (hB ≫ bq) ◁ (𝟙 _ ⊗≫ Pn ▷ (pp ≫ c) ⊗≫ c' ◁ u ▷ c ⊗≫ ηc.inv ⊗≫ 𝟙 _ : (aV ≫ g) ≫ pp ≫ c ⟶ 𝟙 b₃) ⊗≫
          (𝟙 _ ⊗≫ (hB ≫ bq) ◁ ηc.hom ⊗≫ hB ◁ Ni ▷ c ⊗≫ κ ▷ (bq' ≫ c) ⊗≫ 𝟙 _ : hB ≫ bq ⟶ bq' ≫ c) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (hB ≫ bq ≫ aV) ◁ ηg.hom ▷ aV' ⊗≫ (hB ≫ bq ≫ aV ≫ g) ◁ Q.inv ⊗≫
          (hB ≫ bq) ◁ (𝟙 _ ⊗≫ (aV ≫ g) ◁ Q.hom ⊗≫ aV ◁ ηg.inv ▷ aV' ⊗≫ ηV.inv ⊗≫ 𝟙 _ : (aV ≫ g) ≫ pp ≫ c ⟶ 𝟙 b₃) ⊗≫ N' ⊗≫ 𝟙 _ := by
      rw [← hD, hV]
    _ = 𝟙 _ ⊗≫ (hB ≫ bq ≫ aV) ◁ ηg.hom ▷ aV' ⊗≫ (hB ≫ bq ≫ aV ≫ g) ◁ (Q.inv ≫ Q.hom) ⊗≫ (hB ≫ bq ≫ aV) ◁ ηg.inv ▷ aV' ⊗≫
          (hB ≫ bq) ◁ ηV.inv ⊗≫ N' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (hB ≫ bq ≫ aV) ◁ (ηg.hom ≫ ηg.inv) ▷ aV' ⊗≫ (hB ≫ bq) ◁ ηV.inv ⊗≫ N' ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (hB ≫ bq) ◁ ηV.inv ⊗≫ N' ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory

theorem jHeadBottomTop_frame_abs {C : Type u} [Bicategory.{w, v} C] {a₀ a₃ a₄ a₅ a₆ a₈ a₉ a₁₀ a₁₁ : C}
    {h : a₀ ⟶ a₃} {aV : a₃ ⟶ a₄} {X : a₄ ⟶ a₉} {aV' : a₄ ⟶ a₃} {m : a₃ ⟶ a₅} {R2 : a₅ ⟶ a₉} {g : a₄ ⟶ a₆} {g' : a₆ ⟶ a₄}
    {pp : a₆ ⟶ a₈} {c : a₈ ⟶ a₃} {k' : a₉ ⟶ a₁₀} {k : a₁₀ ⟶ a₉} {pre : a₀ ⟶ a₈} {Pp : a₈ ⟶ a₁₁} {d' : a₁₁ ⟶ a₅} {CT : a₅ ⟶ a₉}
    (η1 : 𝟙 a₄ ⟶ g ≫ g') (εi : 𝟙 a₉ ⟶ k' ≫ k) (ε : k' ≫ k ⟶ 𝟙 a₉) (H : X ⟶ aV' ≫ m ≫ R2) (Qi : g' ≫ aV' ⟶ pp ≫ c)
    (Θ : c ≫ m ⟶ Pp ≫ d') (FP : h ≫ aV ≫ g ≫ pp ⟶ pre) (T : R2 ⟶ CT) (U : aV ≫ aV' ⟶ 𝟙 a₃) (N' : h ⟶ pre ≫ c)
    (hε : εi ≫ ε = 𝟙 _)
    (hC : (𝟙 _ ⊗≫ (h ≫ aV) ◁ η1 ▷ aV' ⊗≫ (h ≫ aV ≫ g) ◁ Qi ⊗≫ FP ▷ c ⊗≫ 𝟙 _ : h ≫ aV ≫ aV' ⟶ pre ≫ c) =
      (𝟙 _ ⊗≫ h ◁ U ⊗≫ N' ⊗≫ 𝟙 _ : h ≫ aV ≫ aV' ⟶ pre ≫ c)) :
    (𝟙 _ ⊗≫ (h ≫ aV) ◁ η1 ▷ X ⊗≫ (h ≫ aV ≫ g ≫ g' ≫ X) ◁ εi ⊗≫ (h ≫ aV ≫ g ≫ g') ◁ H ▷ (k' ≫ k) ⊗≫
        (h ≫ aV ≫ g) ◁ Qi ▷ (m ≫ R2 ≫ k' ≫ k) ⊗≫ (h ≫ aV ≫ g ≫ pp) ◁ Θ ▷ (R2 ≫ k' ≫ k) ⊗≫ FP ▷ (Pp ≫ d' ≫ R2 ≫ k' ≫ k) ⊗≫
        (pre ≫ Pp ≫ d' ≫ R2) ◁ ε ⊗≫ (pre ≫ Pp ≫ d') ◁ T ⊗≫ 𝟙 _ : h ≫ aV ≫ X ⟶ pre ≫ Pp ≫ d' ≫ CT) =
      (𝟙 _ ⊗≫ (h ≫ aV) ◁ H ⊗≫ (h ≫ aV ≫ aV' ≫ m) ◁ T ⊗≫ h ◁ U ▷ (m ≫ CT) ⊗≫ N' ▷ (m ≫ CT) ⊗≫ pre ◁ Θ ▷ CT ⊗≫ 𝟙 _ :
        h ≫ aV ≫ X ⟶ pre ≫ Pp ≫ d' ≫ CT) := by
  -- the cells between the insertion `εi` and its removal `ε`, on the letters in front of `k' ⊙ k`
  let A : h ≫ aV ≫ g ≫ g' ≫ X ⟶ pre ≫ Pp ≫ d' ≫ R2 :=
    𝟙 _ ⊗≫ (h ≫ aV ≫ g ≫ g') ◁ H ⊗≫ (h ≫ aV ≫ g) ◁ Qi ▷ (m ≫ R2) ⊗≫ (h ≫ aV ≫ g ≫ pp) ◁ Θ ▷ R2 ⊗≫ FP ▷ (Pp ≫ d' ≫ R2) ⊗≫ 𝟙 _
  -- the cells of the right route in front of the last letter
  let Bc : h ≫ aV ≫ aV' ≫ m ⟶ pre ≫ Pp ≫ d' := 𝟙 _ ⊗≫ h ◁ U ▷ m ⊗≫ N' ▷ m ⊗≫ pre ◁ Θ ⊗≫ 𝟙 _
  have exA := whisker_exchange A εi
  have exB := whisker_exchange FP (Θ ▷ R2)
  have exC := whisker_exchange η1 H
  have exE := whisker_exchange Bc T
  calc
    (𝟙 _ ⊗≫ (h ≫ aV) ◁ η1 ▷ X ⊗≫ (h ≫ aV ≫ g ≫ g' ≫ X) ◁ εi ⊗≫ (h ≫ aV ≫ g ≫ g') ◁ H ▷ (k' ≫ k) ⊗≫
        (h ≫ aV ≫ g) ◁ Qi ▷ (m ≫ R2 ≫ k' ≫ k) ⊗≫ (h ≫ aV ≫ g ≫ pp) ◁ Θ ▷ (R2 ≫ k' ≫ k) ⊗≫ FP ▷ (Pp ≫ d' ≫ R2 ≫ k' ≫ k) ⊗≫
        (pre ≫ Pp ≫ d' ≫ R2) ◁ ε ⊗≫ (pre ≫ Pp ≫ d') ◁ T ⊗≫ 𝟙 _ : h ≫ aV ≫ X ⟶ pre ≫ Pp ≫ d' ≫ CT)
        = 𝟙 _ ⊗≫ (h ≫ aV) ◁ η1 ▷ X ⊗≫ ((h ≫ aV ≫ g ≫ g' ≫ X) ◁ εi ≫ A ▷ (k' ≫ k)) ⊗≫ (pre ≫ Pp ≫ d' ≫ R2) ◁ ε ⊗≫
            (pre ≫ Pp ≫ d') ◁ T ⊗≫ 𝟙 _ := by
      simp only [A]; bicategory
    _ = 𝟙 _ ⊗≫ (h ≫ aV) ◁ η1 ▷ X ⊗≫ A ⊗≫ (pre ≫ Pp ≫ d' ≫ R2) ◁ (εi ≫ ε) ⊗≫ (pre ≫ Pp ≫ d') ◁ T ⊗≫ 𝟙 _ := by
      rw [exA]; bicategory
    _ = 𝟙 _ ⊗≫ (h ≫ aV) ◁ η1 ▷ X ⊗≫ (h ≫ aV ≫ g ≫ g') ◁ H ⊗≫ (h ≫ aV ≫ g) ◁ Qi ▷ (m ≫ R2) ⊗≫
          ((h ≫ aV ≫ g ≫ pp) ◁ (Θ ▷ R2) ≫ FP ▷ ((Pp ≫ d') ≫ R2)) ⊗≫ (pre ≫ Pp ≫ d') ◁ T ⊗≫ 𝟙 _ := by
      rw [hε]; simp only [A]; bicategory
    _ = 𝟙 _ ⊗≫ (h ≫ aV) ◁ (η1 ▷ X ≫ (g ≫ g') ◁ H) ⊗≫ (h ≫ aV ≫ g) ◁ Qi ▷ (m ≫ R2) ⊗≫ FP ▷ (c ≫ m ≫ R2) ⊗≫ pre ◁ Θ ▷ R2 ⊗≫
          (pre ≫ Pp ≫ d') ◁ T ⊗≫ 𝟙 _ := by
      rw [exB]; bicategory
    _ = 𝟙 _ ⊗≫ (h ≫ aV) ◁ H ⊗≫
          (𝟙 _ ⊗≫ (h ≫ aV) ◁ η1 ▷ aV' ⊗≫ (h ≫ aV ≫ g) ◁ Qi ⊗≫ FP ▷ c ⊗≫ 𝟙 _ : h ≫ aV ≫ aV' ⟶ pre ≫ c) ▷ (m ≫ R2) ⊗≫
          pre ◁ Θ ▷ R2 ⊗≫ (pre ≫ Pp ≫ d') ◁ T ⊗≫ 𝟙 _ := by
      rw [← exC]; bicategory
    _ = 𝟙 _ ⊗≫ (h ≫ aV) ◁ H ⊗≫ (Bc ▷ R2 ≫ (pre ≫ Pp ≫ d') ◁ T) ⊗≫ 𝟙 _ := by
      rw [hC]; simp only [Bc]; bicategory
    _ = (𝟙 _ ⊗≫ (h ≫ aV) ◁ H ⊗≫ (h ≫ aV ≫ aV' ≫ m) ◁ T ⊗≫ h ◁ U ▷ (m ≫ CT) ⊗≫ N' ▷ (m ≫ CT) ⊗≫ pre ◁ Θ ▷ CT ⊗≫ 𝟙 _ :
          h ≫ aV ≫ X ⟶ pre ≫ Pp ≫ d' ≫ CT) := by
      rw [← exE]; simp only [Bc]; bicategory

end Cattrace.BottomTopFrameAbstract
