import Cattrace.Bicategory.Monoidal.Weak.CyclicShiftSyllepsisMate.Region6f3FBm7b

/-!
# Region 6f₃FB: brick FB — the f'-side frame identity of Stage 2 (P2.2b + P2.3)

Part module of `lem_cyclic_shift_braiding_syllepsis_compat` (G1 hand SU2, 2026-11-18; CS's DESIGN57.md §7.5.D''', brick FB). In `Y_M` after P2.2a (Region6f3a) the f'-cells `cyclicShiftFPart` (the second-stage re-closing of `f'` — `(S ⊗ hexS R S' R')⁻¹`, `(hexS R S' S ⊗ R')⁻¹`,
`pentVar₃⁻¹` — and B1's two frame cells) are followed, after CS's structural moves, by KillL's opening of `b_{Z,S} ⊗ R'` (cells (3), (1), (4) of
`cyclicShiftKillLStrand`: two unit insertions and `hexS R S' S ⊗ R'`) and by slide_Z's letter preparation of `S ⊗ b_{Z,R'}` (`S ⊗ μ_Z⁻¹`, two
tensorators, `S ⊗ hexS R S' R'`). Each hexagon cell meets its inverse; what remains is a frame identity: the two open triples of `WordR` fused into
`hexSTgt R S' S ⊗ R'` (already in three letters) and `S ⊗ hexSTgt R S' R'` (`tensorLeftComp₃`), and FRAME CELLS ONLY between the associator words —
`Front ≅ a•_{Z,S,R'} ⊙ (a_{R,S',S} ⊗ R')` (B1's head cell through the counit of `a ⊗ R' ⊣ a• ⊗ R'`), the pentagonator `S R S' R'` inverted on the middle
(`a_{S⊗R,S',R'} ⊙ a_{S,R,S'⊗R'} ≅ (a_{S,R,S'} ⊗ R') ⊙ a_{S,Z,R'} ⊙ (S ⊗ a_{R,S',R'})`), and `Back ⊙ a_{S,R',Z} ≅ S ⊗ a_{R',R,S'}` (B1's tail cell
through the unit of `S ⊗ a ⊣ S ⊗ a•`).

* `cyclicShiftKillLOpenCore`, `cyclicShiftKillLOpen` — CS's Region6f3b (landed 7674aec4);
* `cyclicShiftSlideZPrep`, `cyclicShiftFPartKZ` — STUBS with the exact text of CS's Region6f3c (DESIGN57 §7.5.D'''', c7a20494); the import replaces them; `cyclicShiftFrontFrame`, `cyclicShiftBackFrame` — the frame cells; `cyclicShiftFPartFrame` — the right-hand side;
* `fPartKZ_eq_frame : cyclicShiftFPartKZ = cyclicShiftFPartFrame` — brick FB, PROVED (the fourteen moves).
-/

universe w v u
open CategoryTheory Bicategory
namespace Cattrace
namespace BraidedMonoidalBicategory
open MonoidalBicategory SyllepticMonoidalBicategory
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- **(FB)** The f'-cells of `Y_M` with KillL's opening and slide_Z's letter preparation are the tensorator fusion followed by frame cells only:
the fourteen moves. -/
theorem fPartKZ_eq_frame (R R' S S' : B) : cyclicShiftFPartKZ R R' S S' = cyclicShiftFPartFrame R R' S S' := by
  rw [fb_mid₁a, fb_mid₁, fb_mid₂, fb_mid₃a, fb_mid₃, fb_mid₄p, fb_mid₄a, fb_mid₄, fb_mid₅a, fb_mid₅, fb_mid₆a, fb_mid₆, fb_mid₇a, fb_mid₇]

end BraidedMonoidalBicategory
end Cattrace
