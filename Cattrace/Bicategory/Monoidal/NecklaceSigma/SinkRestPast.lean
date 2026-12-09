import Cattrace.Bicategory.Monoidal.NecklaceSigma.JumpCross

/-!
# A sink letter past a cast event on its rest, and a strand's block crossing undone by the pair's jump (hand CL, F1's `Step12`, 2026-10-31)

Two 1-cell equalities behind F1 C1q's `castEnd_g1eRACarry46Step12`: a strand `a` crossing over the pair `(b c)` (`ov`'s letter) followed
by the pair jumping back over `a` is the identity (`braid_braid_eq_id`, the reassociations cancelling), and the sink letter
`assocInv ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R` commutes with an event `k` on its rest whose interchanger with `F` is a cast (here `k` a braid followed
by an associator: `kit_closure`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.MonoidalBicategory

open Cattrace.CastConj Cattrace.BraidedMonoidalBicategory Cattrace.SyllepticMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- A strand `a` over the pair `(b c)` (the `ov` letter with rest `T`), then the pair's jump back over `a`: the identity. -/
theorem ov_jump_cancel (a b c T : B) :
    ((𝟙 a ⊗ₘ assocInv b c T) ≫ assocInv a (b ⊗ c) T ≫ (braid a (b ⊗ c) ⊗ₘ 𝟙 T) ≫ assoc (b ⊗ c) a T ≫ assoc b c (a ⊗ T)) ≫
      (assocInv b c (a ⊗ T) ≫ assocInv (b ⊗ c) a T ≫ (braid (b ⊗ c) a ⊗ₘ 𝟙 T) ≫ assoc a (b ⊗ c) T ≫ (𝟙 a ⊗ₘ assoc b c T)) =
    𝟙 (a ⊗ (b ⊗ (c ⊗ T))) := by
  simp only [Category.assoc]
  rw [reassoc_of% (assoc_comp_assocInv b c (a ⊗ T)), reassoc_of% (assoc_comp_assocInv (b ⊗ c) a T),
    ← reassoc_of% (comp_tensorHom_id (braid a (b ⊗ c)) (braid (b ⊗ c) a) T), braid_braid_eq_id, id_tensorHom_id, Category.id_comp,
    reassoc_of% (assocInv_comp_assoc a (b ⊗ c) T), ← id_tensorHom_comp, assocInv_comp_assoc, id_tensorHom_id]

/-- The sink letter commutes with an event `k` on its rest whose interchanger with the sink is a cast. -/
theorem sinkLetter_rest_past {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) {R R' : B} (k : R ⟶ R') (hk : IsCastIso (blockInterchange F k)) :
    (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ k)) ≫ assocInv y₁ y₂ R' ≫ (F ⊗ₘ 𝟙 R') ≫ lunit R' =
      assocInv y₁ y₂ R ≫ (F ⊗ₘ 𝟙 R) ≫ lunit R ≫ k := by
  obtain ⟨hS, -⟩ := hk
  have h1 : (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ k)) ≫ assocInv y₁ y₂ R' = assocInv y₁ y₂ R ≫ (𝟙 (y₁ ⊗ y₂) ⊗ₘ k) := by
    rw [id_id_tensorHom_eq, ← assoc_eqToHom, ← assocInv_eqToHom, ← Category.assoc, ← Category.assoc, assocInv_comp_assoc, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (𝟙 (y₁ ⊗ y₂) ⊗ₘ k), hS]
  simp only [Category.assoc, id_tensorHom_comp_lunit]

/-- **F1's `Step12` region**: under the nest `x₁ x₂ x₃ a b`, the sink `F` on `(y₁ y₂)` with the rest `c e f`, then `a` over `(b c)`,
the pair `(b c)` back over `a`, and `c` over `(e f)`, equals `c` over `(e f)` below the sink's pair, then the sink with the rest
`e f c`: the strand's crossing and the pair's jump cancel (`ov_jump_cancel`), the sink letter passes the crossing on its rest
(`sinkLetter_rest_past`, the interchanger of `F` with a braid and an associator a cast). -/
@[reassoc]
theorem sink_ov_jump_cross (x₁ x₂ x₃ a b c e f : B) {y₁ y₂ : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) :
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 a ⊗ₘ (𝟙 b ⊗ₘ (assocInv y₁ y₂ (c ⊗ (e ⊗ f)) ≫ (F ⊗ₘ 𝟙 (c ⊗ (e ⊗ f))) ≫ lunit (c ⊗ (e ⊗ f)))))))) ≫
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ ((𝟙 a ⊗ₘ assocInv b c (e ⊗ f)) ≫ assocInv a (b ⊗ c) (e ⊗ f) ≫ (braid a (b ⊗ c) ⊗ₘ 𝟙 (e ⊗ f)) ≫ assoc (b ⊗ c) a (e ⊗ f) ≫ assoc b c (a ⊗ (e ⊗ f)))))) ≫
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (assocInv b c (a ⊗ (e ⊗ f)) ≫ assocInv (b ⊗ c) a (e ⊗ f) ≫ (braid (b ⊗ c) a ⊗ₘ 𝟙 (e ⊗ f)) ≫ assoc a (b ⊗ c) (e ⊗ f) ≫ (𝟙 a ⊗ₘ assoc b c (e ⊗ f)))))) ≫
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 a ⊗ₘ (𝟙 b ⊗ₘ (braid c (e ⊗ f) ≫ assoc e f c)))))) =
    (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 a ⊗ₘ (𝟙 b ⊗ₘ (𝟙 y₁ ⊗ₘ (𝟙 y₂ ⊗ₘ (braid c (e ⊗ f) ≫ assoc e f c)))))))) ≫
      (𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 a ⊗ₘ (𝟙 b ⊗ₘ (assocInv y₁ y₂ (e ⊗ (f ⊗ c)) ≫ (F ⊗ₘ 𝟙 (e ⊗ (f ⊗ c))) ≫ lunit (e ⊗ (f ⊗ c)))))))) := by
  have hc := congrArg (fun z => 𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ z))) (ov_jump_cancel a b c (e ⊗ f))
  have hs := congrArg (fun z => 𝟙 x₁ ⊗ₘ (𝟙 x₂ ⊗ₘ (𝟙 x₃ ⊗ₘ (𝟙 a ⊗ₘ (𝟙 b ⊗ₘ z)))))
    (sinkLetter_rest_past F (braid c (e ⊗ f) ≫ assoc e f c) (by kit_closure))
  simp only [id_tensorHom_comp, id_tensorHom_id, Category.assoc] at hc hs ⊢
  rw [reassoc_of% hc]
  exact hs.symm

end Cattrace.MonoidalBicategory
