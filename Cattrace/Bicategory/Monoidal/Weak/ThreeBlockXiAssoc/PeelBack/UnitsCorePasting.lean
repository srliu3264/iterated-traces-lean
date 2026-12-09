import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Junction PEEL-BACK of brick TΞ, part `UnitsCorePasting`: the pasting lemmas of the round trips (bare bicategory)

Part module of `Cattrace.Bicategory.Monoidal.Weak.ThreeBlockXiAssoc.PeelBack` (DAG node `lem_three_block_xi_peel_back`; helper of
`…PeelBack.UnitsCore`, written by G2 hand t1 for G2 hand pb, 2026-12-02). Source: Stay, the mates of the pentagonator
(`literature/stay-compact-closed-bicategories/src/ccb.tex` l. 1338-1507, 1663-1664); the statements are the agent's.

Two pasting lemmas in a bare bicategory `C`: the 1-cells are free letters (the five edges `aS`, `m`, `Pa`, `c`, `d` of a pentagon and
their adjoint inverses), the 2-cells free isomorphisms (`p` the pentagon cell, `h·` units, `e·` counits), the triangle identities are
hypotheses. No pentagon axiom: in each round trip `p` meets `p⁻¹`. The proofs are `calc` chains of `whisker_exchange` moves written by
the generator `lean/.sandbox/G2/tetra_left_t1/gen/gen_roundtrips.py` with `gen/pathgen.py` (every move: `bicategory` to a focused form of
the composite, then one `rw`).
-/

universe w v u

open CategoryTheory Bicategory

namespace Cattrace

namespace MonoidalBicategory

section Pasting

variable {C : Type u} [Bicategory.{w, v} C]

/-- **Pasting, the round trip `π₁⁻¹`, `π₂`** (bare bicategory; generated calc chain, `gen/gen_roundtrips.py` of G2 hand t1). Letters: `aS`, `m`, `Pa`, `c`, `d` the five edges of the pentagon, primed their adjoint inverses; `p : aS ≫ m ≫ Pa ≅ c ≫ d` the pentagonator, `h·` units, `e·` counits. Moves: `ec⁻¹` and `p⁻¹` are exchanged to the front; each inserted counit pair then meets its closing unit and the zigzag is the identity (`triPa`, `trim`, `triaS`); `p⁻¹`, `p` cancel. -/
theorem pentVar₁_pentVar₂_roundTrip_pasting {o1 o2 o3 o4 o5 : C}
    {aS : o1 ⟶ o2}
    {m : o2 ⟶ o3}
    {Pa : o3 ⟶ o4}
    {c : o1 ⟶ o5}
    {d : o5 ⟶ o4}
    {aS' : o2 ⟶ o1}
    {m' : o3 ⟶ o2}
    {Pa' : o4 ⟶ o3}
    {c' : o5 ⟶ o1}
    {d' : o4 ⟶ o5}
    (p : aS ≫ m ≫ Pa ≅ c ≫ d)
    (ec : c' ≫ c ≅ 𝟙 o5)
    (hd : 𝟙 o5 ≅ d ≫ d')
    (hm : 𝟙 o2 ≅ m ≫ m')
    (em : m' ≫ m ≅ 𝟙 o3)
    (haS : 𝟙 o1 ≅ aS ≫ aS')
    (eaS : aS' ≫ aS ≅ 𝟙 o2)
    (hPa : 𝟙 o3 ≅ Pa ≫ Pa')
    (ePa : Pa' ≫ Pa ≅ 𝟙 o4)
    (triPa : (𝟙 (Pa) ⊗≫ (Pa) ◁ ePa.inv ⊗≫ hPa.inv ▷ (Pa) ⊗≫ 𝟙 (Pa) : Pa ⟶ Pa) = 𝟙 (Pa))
    (trim : (𝟙 (m) ⊗≫ (m) ◁ em.inv ⊗≫ hm.inv ▷ (m) ⊗≫ 𝟙 (m) : m ⟶ m) = 𝟙 (m))
    (triaS : (𝟙 (aS) ⊗≫ (aS) ◁ eaS.inv ⊗≫ haS.inv ▷ (aS) ⊗≫ 𝟙 (aS) : aS ⟶ aS) = 𝟙 (aS)) :
    (𝟙 (d ≫ d') ⊗≫ (d) ◁ (ePa.inv ▷ (d')) ⊗≫ (d ≫ Pa') ◁ (em.inv ▷ (Pa ≫ d')) ⊗≫ (d ≫ Pa' ≫ m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ ec.inv ▷ (d ≫ Pa' ≫ m' ≫ aS' ≫ c) ⊗≫ (c') ◁ (p.inv ▷ (Pa' ≫ m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.inv ▷ (m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS) ◁ (hm.inv ▷ (aS' ≫ c)) ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) : d ≫ d' ⟶ c' ≫ c) =
      𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (c' ≫ c) := by
  calc 𝟙 (d ≫ d') ⊗≫ (d) ◁ (ePa.inv ▷ (d')) ⊗≫ (d ≫ Pa') ◁ (em.inv ▷ (Pa ≫ d')) ⊗≫ (d ≫ Pa' ≫ m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ ec.inv ▷ (d ≫ Pa' ≫ m' ≫ aS' ≫ c) ⊗≫ (c') ◁ (p.inv ▷ (Pa' ≫ m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.inv ▷ (m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS) ◁ (hm.inv ▷ (aS' ≫ c)) ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c)
      = 𝟙 (d ≫ d') ⊗≫ (((𝟙 o5) ≫ d) ◁ (𝟙 (d') ⊗≫ ePa.inv ▷ (d') ⊗≫ (Pa') ◁ (em.inv ▷ (Pa ≫ d')) ⊗≫ (Pa' ≫ m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (Pa' ≫ m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (Pa' ≫ m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (Pa' ≫ m' ≫ aS' ≫ c) : d' ⟶ Pa' ≫ m' ≫ aS' ≫ c) ≫ (ec.inv ▷ (d)) ▷ (Pa' ≫ m' ≫ aS' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (Pa' ≫ m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.inv ▷ (m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS) ◁ (hm.inv ▷ (aS' ≫ c)) ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by bicategory
    _ = 𝟙 (d ≫ d') ⊗≫ ((ec.inv ▷ (d)) ▷ (d') ≫ ((c' ≫ c) ≫ d) ◁ (𝟙 (d') ⊗≫ ePa.inv ▷ (d') ⊗≫ (Pa') ◁ (em.inv ▷ (Pa ≫ d')) ⊗≫ (Pa' ≫ m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (Pa' ≫ m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (Pa' ≫ m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (Pa' ≫ m' ≫ aS' ≫ c) : d' ⟶ Pa' ≫ m' ≫ aS' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (Pa' ≫ m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.inv ▷ (m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS) ◁ (hm.inv ▷ (aS' ≫ c)) ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by rw [whisker_exchange (ec.inv ▷ (d)) (𝟙 (d') ⊗≫ ePa.inv ▷ (d') ⊗≫ (Pa') ◁ (em.inv ▷ (Pa ≫ d')) ⊗≫ (Pa' ≫ m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (Pa' ≫ m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (Pa' ≫ m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (Pa' ≫ m' ≫ aS' ≫ c) : d' ⟶ Pa' ≫ m' ≫ aS' ≫ c)]
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ ((c ≫ d) ◁ (𝟙 (d') ⊗≫ ePa.inv ▷ (d') ⊗≫ (Pa') ◁ (em.inv ▷ (Pa ≫ d')) ⊗≫ (Pa' ≫ m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (Pa' ≫ m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (Pa' ≫ m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (Pa' ≫ m' ≫ aS' ≫ c) : d' ⟶ Pa' ≫ m' ≫ aS' ≫ c) ≫ p.inv ▷ (Pa' ≫ m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.inv ▷ (m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS) ◁ (hm.inv ▷ (aS' ≫ c)) ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by bicategory
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d') ≫ (aS ≫ m ≫ Pa) ◁ (𝟙 (d') ⊗≫ ePa.inv ▷ (d') ⊗≫ (Pa') ◁ (em.inv ▷ (Pa ≫ d')) ⊗≫ (Pa' ≫ m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (Pa' ≫ m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (Pa' ≫ m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (Pa' ≫ m' ≫ aS' ≫ c) : d' ⟶ Pa' ≫ m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.inv ▷ (m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS) ◁ (hm.inv ▷ (aS' ≫ c)) ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by rw [whisker_exchange p.inv (𝟙 (d') ⊗≫ ePa.inv ▷ (d') ⊗≫ (Pa') ◁ (em.inv ▷ (Pa ≫ d')) ⊗≫ (Pa' ≫ m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (Pa' ≫ m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (Pa' ≫ m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (Pa' ≫ m' ≫ aS' ≫ c) : d' ⟶ Pa' ≫ m' ≫ aS' ≫ c)]
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d')) ⊗≫ (c' ≫ aS ≫ m ≫ Pa) ◁ (ePa.inv ▷ (d')) ⊗≫ (c' ≫ aS ≫ m) ◁ ((Pa ≫ Pa') ◁ (𝟙 (Pa ≫ d') ⊗≫ em.inv ▷ (Pa ≫ d') ⊗≫ (m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (m' ≫ aS' ≫ c) : Pa ≫ d' ⟶ m' ≫ aS' ≫ c) ≫ hPa.inv ▷ (m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS) ◁ (hm.inv ▷ (aS' ≫ c)) ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by bicategory
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d')) ⊗≫ (c' ≫ aS ≫ m ≫ Pa) ◁ (ePa.inv ▷ (d')) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.inv ▷ (Pa ≫ d') ≫ (𝟙 o3) ◁ (𝟙 (Pa ≫ d') ⊗≫ em.inv ▷ (Pa ≫ d') ⊗≫ (m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (m' ≫ aS' ≫ c) : Pa ≫ d' ⟶ m' ≫ aS' ≫ c)) ⊗≫ (c' ≫ aS) ◁ (hm.inv ▷ (aS' ≫ c)) ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by rw [whisker_exchange hPa.inv (𝟙 (Pa ≫ d') ⊗≫ em.inv ▷ (Pa ≫ d') ⊗≫ (m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (m' ≫ aS' ≫ c) : Pa ≫ d' ⟶ m' ≫ aS' ≫ c)]
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d')) ⊗≫ (c' ≫ aS ≫ m) ◁ ((𝟙 (Pa) ⊗≫ (Pa) ◁ ePa.inv ⊗≫ hPa.inv ▷ (Pa) ⊗≫ 𝟙 (Pa)) ▷ (d')) ⊗≫ (c' ≫ aS ≫ m) ◁ (em.inv ▷ (Pa ≫ d')) ⊗≫ (c' ≫ aS ≫ m ≫ m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (c' ≫ aS ≫ m ≫ m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (c' ≫ aS ≫ m ≫ m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ (c' ≫ aS) ◁ (hm.inv ▷ (aS' ≫ c)) ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by bicategory
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d')) ⊗≫ (c' ≫ aS ≫ m) ◁ ((𝟙 (Pa)) ▷ (d')) ⊗≫ (c' ≫ aS ≫ m) ◁ (em.inv ▷ (Pa ≫ d')) ⊗≫ (c' ≫ aS ≫ m ≫ m') ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (c' ≫ aS ≫ m ≫ m' ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (c' ≫ aS ≫ m ≫ m' ≫ aS' ≫ c) ◁ hd.inv ⊗≫ (c' ≫ aS) ◁ (hm.inv ▷ (aS' ≫ c)) ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by rw [triPa]
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d')) ⊗≫ (c' ≫ aS ≫ m) ◁ (em.inv ▷ (Pa ≫ d')) ⊗≫ (c' ≫ aS) ◁ ((m ≫ m') ◁ (𝟙 (m ≫ Pa ≫ d') ⊗≫ eaS.inv ▷ (m ≫ Pa ≫ d') ⊗≫ (aS') ◁ (p.hom ▷ (d')) ⊗≫ (aS' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (aS' ≫ c) : m ≫ Pa ≫ d' ⟶ aS' ≫ c) ≫ hm.inv ▷ (aS' ≫ c)) ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by bicategory
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d')) ⊗≫ (c' ≫ aS ≫ m) ◁ (em.inv ▷ (Pa ≫ d')) ⊗≫ (c' ≫ aS) ◁ (hm.inv ▷ (m ≫ Pa ≫ d') ≫ (𝟙 o2) ◁ (𝟙 (m ≫ Pa ≫ d') ⊗≫ eaS.inv ▷ (m ≫ Pa ≫ d') ⊗≫ (aS') ◁ (p.hom ▷ (d')) ⊗≫ (aS' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (aS' ≫ c) : m ≫ Pa ≫ d' ⟶ aS' ≫ c)) ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by rw [whisker_exchange hm.inv (𝟙 (m ≫ Pa ≫ d') ⊗≫ eaS.inv ▷ (m ≫ Pa ≫ d') ⊗≫ (aS') ◁ (p.hom ▷ (d')) ⊗≫ (aS' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (aS' ≫ c) : m ≫ Pa ≫ d' ⟶ aS' ≫ c)]
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d')) ⊗≫ (c' ≫ aS) ◁ ((𝟙 (m) ⊗≫ (m) ◁ em.inv ⊗≫ hm.inv ▷ (m) ⊗≫ 𝟙 (m)) ▷ (Pa ≫ d')) ⊗≫ (c' ≫ aS) ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (c' ≫ aS ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (c' ≫ aS ≫ aS' ≫ c) ◁ hd.inv ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by bicategory
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d')) ⊗≫ (c' ≫ aS) ◁ ((𝟙 (m)) ▷ (Pa ≫ d')) ⊗≫ (c' ≫ aS) ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (c' ≫ aS ≫ aS') ◁ (p.hom ▷ (d')) ⊗≫ (c' ≫ aS ≫ aS' ≫ c) ◁ hd.inv ⊗≫ (c') ◁ (haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by rw [trim]
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d')) ⊗≫ (c' ≫ aS) ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (c') ◁ ((aS ≫ aS') ◁ (𝟙 (aS ≫ m ≫ Pa ≫ d') ⊗≫ p.hom ▷ (d') ⊗≫ (c) ◁ hd.inv ⊗≫ 𝟙 (c) : aS ≫ m ≫ Pa ≫ d' ⟶ c) ≫ haS.inv ▷ (c)) ⊗≫ 𝟙 (c' ≫ c) := by bicategory
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d')) ⊗≫ (c' ≫ aS) ◁ (eaS.inv ▷ (m ≫ Pa ≫ d')) ⊗≫ (c') ◁ (haS.inv ▷ (aS ≫ m ≫ Pa ≫ d') ≫ (𝟙 o1) ◁ (𝟙 (aS ≫ m ≫ Pa ≫ d') ⊗≫ p.hom ▷ (d') ⊗≫ (c) ◁ hd.inv ⊗≫ 𝟙 (c) : aS ≫ m ≫ Pa ≫ d' ⟶ c)) ⊗≫ 𝟙 (c' ≫ c) := by rw [whisker_exchange haS.inv (𝟙 (aS ≫ m ≫ Pa ≫ d') ⊗≫ p.hom ▷ (d') ⊗≫ (c) ◁ hd.inv ⊗≫ 𝟙 (c) : aS ≫ m ≫ Pa ≫ d' ⟶ c)]
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d')) ⊗≫ (c') ◁ ((𝟙 (aS) ⊗≫ (aS) ◁ eaS.inv ⊗≫ haS.inv ▷ (aS) ⊗≫ 𝟙 (aS)) ▷ (m ≫ Pa ≫ d')) ⊗≫ (c') ◁ (p.hom ▷ (d')) ⊗≫ (c' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (c' ≫ c) := by bicategory
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ (p.inv ▷ (d')) ⊗≫ (c') ◁ ((𝟙 (aS)) ▷ (m ≫ Pa ≫ d')) ⊗≫ (c') ◁ (p.hom ▷ (d')) ⊗≫ (c' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (c' ≫ c) := by rw [triaS]
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ ((p.inv ≫ p.hom) ▷ (d')) ⊗≫ (c' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (c' ≫ c) := by bicategory
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c') ◁ ((𝟙 (c ≫ d)) ▷ (d')) ⊗≫ (c' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (c' ≫ c) := by rw [Iso.inv_hom_id]
    _ = 𝟙 (d ≫ d') ⊗≫ ec.inv ▷ (d ≫ d') ⊗≫ (c' ≫ c) ◁ hd.inv ⊗≫ 𝟙 (c' ≫ c) := by bicategory

/-- **Pasting, the round trip `π₂⁻¹`, `π•`** (bare bicategory; generated calc chain). Letters as in `pentVar₁_pentVar₂_roundTrip_pasting`. Moves: the unit `hc`, `hd` of `π•` and its `p⁻¹` are exchanged to the front; each inserted unit pair then meets a counit of `π•` and the zigzag is the identity (`triaS`, `trim`, `triPa`); `p⁻¹`, `p` cancel; the unit `hc` meets the counit of `π₂⁻¹` (`tric`). -/
theorem pentVar₂_pentRev_roundTrip_pasting {o1 o2 o3 o4 o5 : C}
    {aS : o1 ⟶ o2}
    {m : o2 ⟶ o3}
    {Pa : o3 ⟶ o4}
    {c : o1 ⟶ o5}
    {d : o5 ⟶ o4}
    {aS' : o2 ⟶ o1}
    {m' : o3 ⟶ o2}
    {Pa' : o4 ⟶ o3}
    {c' : o5 ⟶ o1}
    {d' : o4 ⟶ o5}
    (p : aS ≫ m ≫ Pa ≅ c ≫ d)
    (hc : 𝟙 o1 ≅ c ≫ c')
    (ec : c' ≫ c ≅ 𝟙 o5)
    (hd : 𝟙 o5 ≅ d ≫ d')
    (hm : 𝟙 o2 ≅ m ≫ m')
    (em : m' ≫ m ≅ 𝟙 o3)
    (haS : 𝟙 o1 ≅ aS ≫ aS')
    (eaS : aS' ≫ aS ≅ 𝟙 o2)
    (hPa : 𝟙 o3 ≅ Pa ≫ Pa')
    (ePa : Pa' ≫ Pa ≅ 𝟙 o4)
    (triaS : (𝟙 (aS) ⊗≫ haS.hom ▷ (aS) ⊗≫ (aS) ◁ eaS.hom ⊗≫ 𝟙 (aS) : aS ⟶ aS) = 𝟙 (aS))
    (trim : (𝟙 (m) ⊗≫ hm.hom ▷ (m) ⊗≫ (m) ◁ em.hom ⊗≫ 𝟙 (m) : m ⟶ m) = 𝟙 (m))
    (triPa : (𝟙 (Pa) ⊗≫ hPa.hom ▷ (Pa) ⊗≫ (Pa) ◁ ePa.hom ⊗≫ 𝟙 (Pa) : Pa ⟶ Pa) = 𝟙 (Pa))
    (tric : (𝟙 (c') ⊗≫ (c') ◁ hc.hom ⊗≫ ec.hom ▷ (c') ⊗≫ 𝟙 (c') : c' ⟶ c') = 𝟙 (c')) :
    (𝟙 (c' ≫ c) ⊗≫ (c') ◁ (haS.hom ▷ (c)) ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (aS' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ aS' ≫ c)) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ aS' ≫ c)) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ aS' ≫ c) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS') ◁ (hc.hom ▷ (c)) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa' ≫ m') ◁ (eaS.hom ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa') ◁ (em.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') : c' ≫ c ⟶ d ≫ d') =
      𝟙 (c' ≫ c) ⊗≫ hd.hom ▷ (c' ≫ c) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by
  calc 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (haS.hom ▷ (c)) ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (aS' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ aS' ≫ c)) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ aS' ≫ c)) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ aS' ≫ c) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS') ◁ (hc.hom ▷ (c)) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa' ≫ m') ◁ (eaS.hom ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa') ◁ (em.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d')
      = 𝟙 (c' ≫ c) ⊗≫ ((𝟙 (c') ⊗≫ (c') ◁ haS.hom ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (aS')) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ aS')) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ aS')) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ aS') ⊗≫ 𝟙 (d ≫ Pa' ≫ m' ≫ aS') : c' ⟶ d ≫ Pa' ≫ m' ≫ aS') ▷ (𝟙 o1) ≫ (d ≫ Pa' ≫ m' ≫ aS') ◁ hc.hom) ▷ (c) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa' ≫ m') ◁ (eaS.hom ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa') ◁ (em.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory
    _ = 𝟙 (c' ≫ c) ⊗≫ ((c') ◁ hc.hom ≫ (𝟙 (c') ⊗≫ (c') ◁ haS.hom ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (aS')) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ aS')) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ aS')) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ aS') ⊗≫ 𝟙 (d ≫ Pa' ≫ m' ≫ aS') : c' ⟶ d ≫ Pa' ≫ m' ≫ aS') ▷ (c ≫ c')) ▷ (c) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa' ≫ m') ◁ (eaS.hom ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa') ◁ (em.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by rw [← whisker_exchange (𝟙 (c') ⊗≫ (c') ◁ haS.hom ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (aS')) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ aS')) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ aS')) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ aS') ⊗≫ 𝟙 (d ≫ Pa' ≫ m' ≫ aS') : c' ⟶ d ≫ Pa' ≫ m' ≫ aS') hc.hom]
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (((𝟙 (c') ⊗≫ (c') ◁ haS.hom ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (aS')) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ aS')) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ aS')) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ aS') ⊗≫ 𝟙 (d ≫ Pa' ≫ m' ≫ aS') : c' ⟶ d ≫ Pa' ≫ m' ≫ aS') ▷ (c)) ▷ (𝟙 o5) ≫ ((d ≫ Pa' ≫ m' ≫ aS') ≫ c) ◁ hd.hom) ▷ (c' ≫ c) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa' ≫ m') ◁ (eaS.hom ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa') ◁ (em.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (((c') ≫ c) ◁ hd.hom ≫ ((𝟙 (c') ⊗≫ (c') ◁ haS.hom ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (aS')) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ aS')) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ aS')) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ aS') ⊗≫ 𝟙 (d ≫ Pa' ≫ m' ≫ aS') : c' ⟶ d ≫ Pa' ≫ m' ≫ aS') ▷ (c)) ▷ (d ≫ d')) ▷ (c' ≫ c) ⊗≫ (d ≫ Pa' ≫ m' ≫ aS') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa' ≫ m') ◁ (eaS.hom ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa') ◁ (em.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by rw [← whisker_exchange ((𝟙 (c') ⊗≫ (c') ◁ haS.hom ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (aS')) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ aS')) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ aS')) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ aS') ⊗≫ 𝟙 (d ≫ Pa' ≫ m' ≫ aS') : c' ⟶ d ≫ Pa' ≫ m' ≫ aS') ▷ (c)) hd.hom]
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ ((𝟙 (c') ⊗≫ (c') ◁ haS.hom ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (aS')) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ aS')) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ aS')) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ aS') ⊗≫ 𝟙 (d ≫ Pa' ≫ m' ≫ aS') : c' ⟶ d ≫ Pa' ≫ m' ≫ aS') ▷ (c ≫ d) ≫ (d ≫ Pa' ≫ m' ≫ aS') ◁ p.inv) ▷ (d' ≫ c' ≫ c) ⊗≫ (d ≫ Pa' ≫ m') ◁ (eaS.hom ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa') ◁ (em.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ ((c') ◁ p.inv ≫ (𝟙 (c') ⊗≫ (c') ◁ haS.hom ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (aS')) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ aS')) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ aS')) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ aS') ⊗≫ 𝟙 (d ≫ Pa' ≫ m' ≫ aS') : c' ⟶ d ≫ Pa' ≫ m' ≫ aS') ▷ (aS ≫ m ≫ Pa)) ▷ (d' ≫ c' ≫ c) ⊗≫ (d ≫ Pa' ≫ m') ◁ (eaS.hom ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d ≫ Pa') ◁ (em.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by rw [← whisker_exchange (𝟙 (c') ⊗≫ (c') ◁ haS.hom ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (aS')) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ aS')) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ aS')) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ aS') ⊗≫ 𝟙 (d ≫ Pa' ≫ m' ≫ aS') : c' ⟶ d ≫ Pa' ≫ m' ≫ aS') p.inv]
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (c') ◁ (haS.hom ▷ (aS ≫ m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ ((𝟙 (c' ≫ aS) ⊗≫ (c' ≫ aS) ◁ hm.hom ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m')) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m')) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m') ⊗≫ 𝟙 (d ≫ Pa' ≫ m') : c' ≫ aS ⟶ d ≫ Pa' ≫ m') ▷ (aS' ≫ aS) ≫ (d ≫ Pa' ≫ m') ◁ eaS.hom) ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c) ⊗≫ (d ≫ Pa') ◁ (em.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (c') ◁ (haS.hom ▷ (aS ≫ m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ ((c' ≫ aS) ◁ eaS.hom ≫ (𝟙 (c' ≫ aS) ⊗≫ (c' ≫ aS) ◁ hm.hom ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m')) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m')) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m') ⊗≫ 𝟙 (d ≫ Pa' ≫ m') : c' ≫ aS ⟶ d ≫ Pa' ≫ m') ▷ (𝟙 o2)) ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c) ⊗≫ (d ≫ Pa') ◁ (em.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by rw [← whisker_exchange (𝟙 (c' ≫ aS) ⊗≫ (c' ≫ aS) ◁ hm.hom ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m')) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m')) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m') ⊗≫ 𝟙 (d ≫ Pa' ≫ m') : c' ≫ aS ⟶ d ≫ Pa' ≫ m') eaS.hom]
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (c') ◁ ((𝟙 (aS) ⊗≫ haS.hom ▷ (aS) ⊗≫ (aS) ◁ eaS.hom ⊗≫ 𝟙 (aS)) ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ m ≫ Pa ≫ d' ≫ c' ≫ c) ⊗≫ (d ≫ Pa') ◁ (em.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (c') ◁ ((𝟙 (aS)) ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (m' ≫ m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ m' ≫ m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ m' ≫ m ≫ Pa ≫ d' ≫ c' ≫ c) ⊗≫ (d ≫ Pa') ◁ (em.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by rw [triaS]
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ ((𝟙 (c' ≫ aS ≫ m) ⊗≫ (c' ≫ aS ≫ m) ◁ hPa.hom ⊗≫ (c') ◁ (p.hom ▷ (Pa')) ⊗≫ ec.hom ▷ (d ≫ Pa') ⊗≫ 𝟙 (d ≫ Pa') : c' ≫ aS ≫ m ⟶ d ≫ Pa') ▷ (m' ≫ m) ≫ (d ≫ Pa') ◁ em.hom) ▷ (Pa ≫ d' ≫ c' ≫ c) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS) ◁ (hm.hom ▷ (m ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ ((c' ≫ aS ≫ m) ◁ em.hom ≫ (𝟙 (c' ≫ aS ≫ m) ⊗≫ (c' ≫ aS ≫ m) ◁ hPa.hom ⊗≫ (c') ◁ (p.hom ▷ (Pa')) ⊗≫ ec.hom ▷ (d ≫ Pa') ⊗≫ 𝟙 (d ≫ Pa') : c' ≫ aS ≫ m ⟶ d ≫ Pa') ▷ (𝟙 o3)) ▷ (Pa ≫ d' ≫ c' ≫ c) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by rw [← whisker_exchange (𝟙 (c' ≫ aS ≫ m) ⊗≫ (c' ≫ aS ≫ m) ◁ hPa.hom ⊗≫ (c') ◁ (p.hom ▷ (Pa')) ⊗≫ ec.hom ▷ (d ≫ Pa') ⊗≫ 𝟙 (d ≫ Pa') : c' ≫ aS ≫ m ⟶ d ≫ Pa') em.hom]
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS) ◁ ((𝟙 (m) ⊗≫ hm.hom ▷ (m) ⊗≫ (m) ◁ em.hom ⊗≫ 𝟙 (m)) ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ Pa ≫ d' ≫ c' ≫ c) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS) ◁ ((𝟙 (m)) ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ (c') ◁ (p.hom ▷ (Pa' ≫ Pa ≫ d' ≫ c' ≫ c)) ⊗≫ ec.hom ▷ (d ≫ Pa' ≫ Pa ≫ d' ≫ c' ≫ c) ⊗≫ (d) ◁ (ePa.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by rw [trim]
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ ((𝟙 (c' ≫ aS ≫ m ≫ Pa) ⊗≫ (c') ◁ p.hom ⊗≫ ec.hom ▷ (d) ⊗≫ 𝟙 (d) : c' ≫ aS ≫ m ≫ Pa ⟶ d) ▷ (Pa' ≫ Pa) ≫ (d) ◁ ePa.hom) ▷ (d' ≫ c' ≫ c) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ (hPa.hom ▷ (Pa ≫ d' ≫ c' ≫ c)) ⊗≫ ((c' ≫ aS ≫ m ≫ Pa) ◁ ePa.hom ≫ (𝟙 (c' ≫ aS ≫ m ≫ Pa) ⊗≫ (c') ◁ p.hom ⊗≫ ec.hom ▷ (d) ⊗≫ 𝟙 (d) : c' ≫ aS ≫ m ≫ Pa ⟶ d) ▷ (𝟙 o4)) ▷ (d' ≫ c' ≫ c) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by rw [← whisker_exchange (𝟙 (c' ≫ aS ≫ m ≫ Pa) ⊗≫ (c') ◁ p.hom ⊗≫ ec.hom ▷ (d) ⊗≫ 𝟙 (d) : c' ≫ aS ≫ m ≫ Pa ⟶ d) ePa.hom]
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ ((𝟙 (Pa) ⊗≫ hPa.hom ▷ (Pa) ⊗≫ (Pa) ◁ ePa.hom ⊗≫ 𝟙 (Pa)) ▷ (d' ≫ c' ≫ c)) ⊗≫ (c') ◁ (p.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ ec.hom ▷ (d ≫ d' ≫ c' ≫ c) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ (p.inv ▷ (d' ≫ c' ≫ c)) ⊗≫ (c' ≫ aS ≫ m) ◁ ((𝟙 (Pa)) ▷ (d' ≫ c' ≫ c)) ⊗≫ (c') ◁ (p.hom ▷ (d' ≫ c' ≫ c)) ⊗≫ ec.hom ▷ (d ≫ d' ≫ c' ≫ c) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by rw [triPa]
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ ((p.inv ≫ p.hom) ▷ (d' ≫ c' ≫ c)) ⊗≫ ec.hom ▷ (d ≫ d' ≫ c' ≫ c) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (c' ≫ c) ◁ (hd.hom ▷ (c' ≫ c)) ⊗≫ (c') ◁ ((𝟙 (c ≫ d)) ▷ (d' ≫ c' ≫ c)) ⊗≫ ec.hom ▷ (d ≫ d' ≫ c' ≫ c) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by rw [Iso.inv_hom_id]
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ ((c' ≫ c) ◁ hd.hom ≫ ec.hom ▷ (d ≫ d')) ▷ (c' ≫ c) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory
    _ = 𝟙 (c' ≫ c) ⊗≫ (c') ◁ (hc.hom ▷ (c)) ⊗≫ (ec.hom ▷ (𝟙 o5) ≫ (𝟙 o5) ◁ hd.hom) ▷ (c' ≫ c) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by rw [whisker_exchange ec.hom hd.hom]
    _ = 𝟙 (c' ≫ c) ⊗≫ (𝟙 (c') ⊗≫ (c') ◁ hc.hom ⊗≫ ec.hom ▷ (c') ⊗≫ 𝟙 (c')) ▷ (c) ⊗≫ hd.hom ▷ (c' ≫ c) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory
    _ = 𝟙 (c' ≫ c) ⊗≫ (𝟙 (c')) ▷ (c) ⊗≫ hd.hom ▷ (c' ≫ c) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by rw [tric]
    _ = 𝟙 (c' ≫ c) ⊗≫ hd.hom ▷ (c' ≫ c) ⊗≫ (d ≫ d') ◁ ec.hom ⊗≫ 𝟙 (d ≫ d') := by bicategory

end Pasting

end MonoidalBicategory

end Cattrace
