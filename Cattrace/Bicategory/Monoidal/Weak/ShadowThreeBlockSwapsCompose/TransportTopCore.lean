import Cattrace.Bicategory.ComponentModification
import Cattrace.Bicategory.Monoidal.SlotRemovalSteps
import Cattrace.Bicategory.Monoidal.Weak.ShadowThreeBlockSwapsCompose.TransportBotCore

/-!
# The generic core of the closing half of transport (B) — sub-lemmas over a bicategory

Companion of `Weak.ShadowThreeBlockSwapsCompose.TransportTop` (DAG node `lem_three_block_swaps_transport_top`, S4-S7) in the pattern of TB2's
`TransportBotCore` for (A): the sorting of the closing half `σ^{open}_1 ; omegaBotClose₃ ; RebracketFront₃ ; RebracketBack₃ = omegaTopClose₁ ;
T^{top}_1` is done over a bare bicategory `C` with the letters as variables and the region identities as hypotheses, and the two sides are
identified with the instances afterwards (`closeLHS_hom`, `closeRHS_hom` of `TransportTopRegions`). (B) is NOT an instance of TB2's
`stbs_closeA_core`: there the cells after `σ_open` are `ω^{top}`'s (`strandShiftSecond`, `topCloseGen`) and `T^{bot}`'s level cells are
`stbs_botNat⁻¹` (the word `b ⊙ a`, `assocNat`), here they are `ω^{bot}`'s (`strandShiftFirst`, `botCloseGen`, `evalTail`, the (w5) renesting) and
`T^{top}`'s are `stbs_tgtNat⁻¹` — the core `b_{(g⊗h,f)}⁻¹ ; (a•)_{(g,h,f)}⁻¹` under the tail `a• ⊙ a`, with the counit cells moving the tail
(`stbs_tgtNat_hom_counit`); so the levels telescope by COUNITS, not units, and the E-level needs the mate of `a`'s cell against `a•`'s.
Source: the node (the agent's lemma on Figure `fig:shadow_isomorphism_assoc`, `literature/iterated_traces-src/iterated_traces.tex` l. 1111).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.ShadowDatum

open MonoidalBicategory

section ClosingCoreB

variable {C : Type u} [Bicategory.{w, v} C]

/-- **S4, one level's counit sandwich** (the closing half of transport (B), the C- and the box level): the tail `t` re-created after the letter
`c'` by `ε⁻¹`, the core's cell `κ` inverted under it, the tail removed again by `ε` — is the core's cell inverted alone (one `whisker_exchange`,
`ε⁻¹ ; ε = 𝟙`). With `κ = compNat (assocInvNat g h f) (braidNat (g ⊗ h) f)`, `t = a• ⊙ a` at the target triple and `ε = assocCounit`, this is
`(stbs_tgtNat g h f)⁻¹` stripped of its leading `ε` at the source triple: the counits of consecutive levels of `T^{top}` cancel in pairs.
Generic over a bicategory `C`. -/
theorem stbs_closeB_level_pair {A A' M M' : C} {w : A ⟶ A'} {c : A ⟶ M} {w' : M ⟶ M'} {c' : A' ⟶ M'} {t : M' ⟶ M'}
    (κ : c ≫ w' ≅ w ≫ c') (ε : t ≅ 𝟙 M') :
    w ◁ (c' ◁ ε.inv) ≫ (α_ w c' t).inv ≫ κ.inv ▷ t ≫ (α_ c w' t).hom ≫ c ◁ (w' ◁ ε.hom) =
      w ◁ (ρ_ c').hom ≫ κ.inv ≫ c ◁ (ρ_ w').inv := by
  calc _ = (α_ w c' (𝟙 M')).inv ≫ (w ≫ c') ◁ ε.inv ≫ κ.inv ▷ t ≫ (α_ c w' t).hom ≫ c ◁ (w' ◁ ε.hom) := by
        bicategory
    _ = (α_ w c' (𝟙 M')).inv ≫ κ.inv ▷ (𝟙 M') ≫ (c ≫ w') ◁ ε.inv ≫ (α_ c w' t).hom ≫ c ◁ (w' ◁ ε.hom) := by
        rw [whisker_exchange_assoc]
    _ = (α_ w c' (𝟙 M')).inv ≫ κ.inv ▷ (𝟙 M') ≫ (c ≫ w') ◁ (ε.inv ≫ ε.hom) ≫ (α_ c w' (𝟙 M')).hom := by
        bicategory
    _ = _ := by rw [Iso.inv_hom_id, whiskerLeft_id]; bicategory

/-- **S4, the E-level mate** (the closing half of transport (B), where it differs from (A)): on the left `evalTail` creates `a₀ = a_{I,I,I}` by
`et1` (`lunitUnitMerge`) and carries it before the evaluations by `anE` (`assocNat E'_P E'_S E'_R`); on the right `swapTopBlock`'s unit `ηE`
(`assocUnit` at the evaluation blocks) inserts `aE ⊙ aE'`, `(stbs_tgtNat E'_P E'_S E'_R)⁻¹`'s `ainE⁻¹` (`assocInvNat⁻¹`) carries `aE'` past the
evaluations as `a₀' = a•_{I,I,I}`, and `unitSwapTopSuf`'s counit `ε₀` removes `a₀' ⊙ a₀` after `et1`. Equal by the modification axiom `H3` of the
unit (`assocUnit_isModif`, through TB2's `stbs_closeA_level_pair`: `aE ◁ ainE⁻¹ ; anE⁻¹ ▷ a₀' = ηE⁻¹ ▷ w₂ ; w₂ ◁ η₀`), two `whisker_exchange`s
carrying `et1` and `ε₀` to the letter `a₀`, and the LEFT triangle identity `H4` of `a₀ ⊣ a₀'` (`η₀ ▷ a₀ ⊗≫ a₀ ◁ ε₀ = λ_ ≫ ρ_⁻¹`,
`Bicategory.Equivalence.left_triangle_hom`). Generic over a bicategory `C`. -/
theorem stbs_closeB_eval_mate {H₁ H₃ A₁ A₂ A₃ A₀ : C} {w₂ : H₁ ⟶ A₁} {w₂'' : H₃ ⟶ A₂} {aE : H₁ ⟶ H₃} {aE' : H₃ ⟶ H₁}
    {a₀ : A₁ ⟶ A₂} {a₀' : A₂ ⟶ A₁} {w₃ : A₁ ⟶ A₃} {w₃' : A₂ ⟶ A₃} {L : A₃ ⟶ A₀}
    (η₀ : 𝟙 A₁ ≅ a₀ ≫ a₀') (ε₀ : a₀' ≫ a₀ ≅ 𝟙 A₂) (ηE : 𝟙 H₁ ≅ aE ≫ aE')
    (anE : w₂ ≫ a₀ ≅ aE ≫ w₂'') (ainE : w₂'' ≫ a₀' ≅ aE' ≫ w₂) (et1 : w₃ ≫ L ≅ a₀ ≫ w₃' ≫ L)
    (H3 : w₂ ◁ η₀.hom ≫ (compNat anE ainE).hom = (idNat w₂).hom ≫ ηE.hom ▷ w₂)
    (H4 : η₀.hom ▷ a₀ ⊗≫ a₀ ◁ ε₀.hom = (λ_ a₀).hom ≫ (ρ_ a₀).inv) :
    (𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ ηE.hom ▷ (w₂ ≫ w₃ ≫ L) ⊗≫ aE ◁ (ainE.inv ▷ (w₃ ≫ L)) ⊗≫ (aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫
        (aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) : w₂ ≫ w₃ ≫ L ⟶ aE ≫ w₂'' ≫ w₃' ≫ L) =
      𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ w₂ ◁ et1.hom ⊗≫ anE.hom ▷ (w₃' ≫ L) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) := by
  have LP := stbs_closeA_level_pair ηE η₀ anE ainE H3
  have H4' : η₀.hom ▷ a₀ ≫ (α_ a₀ a₀' a₀).hom ≫ a₀ ◁ ε₀.hom = (λ_ a₀).hom ≫ (ρ_ a₀).inv := by
    rw [← H4]; bicategory
  calc _ = 𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ ηE.hom ▷ (w₂ ≫ w₃ ≫ L) ⊗≫ aE ◁ (ainE.inv ▷ (w₃ ≫ L)) ⊗≫
          ((anE.inv ≫ anE.hom) ▷ (a₀' ≫ w₃ ≫ L)) ⊗≫ (aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫
          (aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) := by
        rw [Iso.inv_hom_id, id_whiskerRight]; bicategory
    _ = 𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ ((ηE.hom ▷ w₂ ⊗≫ (𝟙 ((aE ≫ aE') ≫ w₂) ⊗≫ aE ◁ ainE.inv ⊗≫ anE.inv ▷ a₀' ⊗≫ 𝟙 (w₂ ≫ a₀ ≫ a₀')) ⊗≫
          anE.hom ▷ a₀') ▷ (w₃ ≫ L)) ⊗≫ (aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫
          (aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) := by
        bicategory
    _ = 𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ ((ηE.hom ▷ w₂ ⊗≫ (𝟙 ((aE ≫ aE') ≫ w₂) ⊗≫ ηE.inv ▷ w₂ ⊗≫ w₂ ◁ η₀.hom ⊗≫ 𝟙 (w₂ ≫ a₀ ≫ a₀')) ⊗≫
          anE.hom ▷ a₀') ▷ (w₃ ≫ L)) ⊗≫ (aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫
          (aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) := by
        rw [LP]
    _ = 𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ (((ηE.hom ▷ w₂ ≫ ηE.inv ▷ w₂) ⊗≫ w₂ ◁ η₀.hom ⊗≫ anE.hom ▷ a₀' ⊗≫ 𝟙 ((aE ≫ w₂'') ≫ a₀')) ▷ (w₃ ≫ L)) ⊗≫
          (aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) := by
        bicategory
    _ = 𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ w₂ ◁ (η₀.hom ▷ (w₃ ≫ L)) ⊗≫
          (anE.hom ▷ (a₀' ≫ w₃ ≫ L) ≫ (aE ≫ w₂'') ◁ (a₀' ◁ et1.hom)) ⊗≫
          (aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) := by
        rw [hom_inv_whiskerRight]; bicategory
    _ = 𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ w₂ ◁ (η₀.hom ▷ (w₃ ≫ L)) ⊗≫
          ((w₂ ≫ a₀) ◁ (a₀' ◁ et1.hom) ≫ anE.hom ▷ (a₀' ≫ a₀ ≫ w₃' ≫ L)) ⊗≫
          (aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) := by
        rw [← whisker_exchange]
    _ = 𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ w₂ ◁ (η₀.hom ▷ (w₃ ≫ L) ≫ (a₀ ≫ a₀') ◁ et1.hom) ⊗≫
          anE.hom ▷ (a₀' ≫ a₀ ≫ w₃' ≫ L) ⊗≫ (aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) := by
        bicategory
    _ = 𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ w₂ ◁ (𝟙 A₁ ◁ et1.hom ≫ η₀.hom ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫
          anE.hom ▷ (a₀' ≫ a₀ ≫ w₃' ≫ L) ⊗≫ (aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) := by
        rw [← whisker_exchange]
    _ = 𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ w₂ ◁ et1.hom ⊗≫ w₂ ◁ (η₀.hom ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫
          (anE.hom ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L) ≫ (aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L))) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) := by
        bicategory
    _ = 𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ w₂ ◁ et1.hom ⊗≫ w₂ ◁ (η₀.hom ▷ (a₀ ≫ w₃' ≫ L)) ⊗≫
          ((w₂ ≫ a₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ≫ anE.hom ▷ (𝟙 A₂ ≫ w₃' ≫ L)) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) := by
        rw [← whisker_exchange]
    _ = 𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ w₂ ◁ et1.hom ⊗≫
          w₂ ◁ ((η₀.hom ▷ a₀ ≫ (α_ a₀ a₀' a₀).hom ≫ a₀ ◁ ε₀.hom) ▷ (w₃' ≫ L)) ⊗≫
          anE.hom ▷ (𝟙 A₂ ≫ w₃' ≫ L) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) := by
        bicategory
    _ = _ := by rw [H4']; bicategory

/-- **The prefix core of the closing half of transport (B)** (S4/S6 at the prefix, the C- and the box level). LEFT: the three prefix cells of the
opened swap (`σpre`, `βC⁻¹`, `βX⁻¹`) and the renesting of `omegaBotRebracketFront` (`lius`, `ainC⁻¹`, `ainX⁻¹`). RIGHT: `uspre`
(`unitSwapTopPre`), the two inverted `stbs_tgtNat` (each: the counit cells `ε ▷ ; λ_ ; ρ_⁻¹ ; ◁ ε'⁻¹` moving the tail `a• ⊙ a` from the source
triple to the target triple, then the core `compNat ain β` inverted under the tail) and `swapTopBlock`'s first counit `εX`. Proof: `H5` writes
`uspre` as `σpre ; lius ; ε₀⁻¹`; the counits telescope (`ε₀⁻¹ ; ε₀`, then `stbs_closeB_level_pair` at the C- and the box level); `compNat` unfolds
to `β⁻¹ ; ain⁻¹`; two `whisker_exchange`s reorder the left side. Generic over a bicategory `C`. -/
theorem stbs_closeB_prefix_core
    {A₀ A₁ A₂ A₄ B₁ B₁' B₂ B₃ D₁ D₁' D₂ D₃ : C}
    {l : A₀ ⟶ A₄} {m' : A₄ ⟶ A₁} {m : A₄ ⟶ A₂} {b₀ : A₂ ⟶ A₁} {a₀' : A₁ ⟶ A₂} {a₀ : A₂ ⟶ A₁}
    {c : A₁ ⟶ B₁} {c' : A₂ ⟶ B₂} {c'' : A₁ ⟶ B₃} {bC : B₂ ⟶ B₁} {aC' : B₃ ⟶ B₂} {aC'' : B₁ ⟶ B₁'} {aC₂ : B₁' ⟶ B₁}
    {x : B₁ ⟶ D₁} {x' : B₂ ⟶ D₂} {x'' : B₃ ⟶ D₃} {bX : D₂ ⟶ D₁} {aX' : D₃ ⟶ D₂} {aX'' : D₁ ⟶ D₁'} {aX₂ : D₁' ⟶ D₁}
    (σpre : l ≫ m' ≅ l ≫ m ≫ b₀) (lius : l ≫ m ≅ l ≫ m' ≫ a₀')
    (uspre : l ≫ m' ≅ l ≫ m' ≫ ((a₀' ≫ b₀ ≫ a₀') ≫ a₀))
    (ε₀ : a₀' ≫ a₀ ≅ 𝟙 A₁) (εC : aC'' ≫ aC₂ ≅ 𝟙 B₁) (εX : aX'' ≫ aX₂ ≅ 𝟙 D₁)
    (βC : c' ≫ bC ≅ b₀ ≫ c) (ainC : c'' ≫ aC' ≅ a₀' ≫ c')
    (βX : x' ≫ bX ≅ bC ≫ x) (ainX : x'' ≫ aX' ≅ aC' ≫ x')
    (H5 : uspre.hom = 𝟙 _ ⊗≫ σpre.hom ⊗≫ lius.hom ▷ b₀ ⊗≫ (l ≫ m' ≫ a₀' ≫ b₀) ◁ ε₀.inv ⊗≫ 𝟙 _) :
    (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m ≫ c') ◁ βX.inv ⊗≫
      lius.hom ▷ (c' ≫ x' ≫ bX) ⊗≫ (l ≫ m') ◁ (ainC.inv ▷ (x' ≫ bX)) ⊗≫ (l ≫ m' ≫ c'') ◁ (ainX.inv ▷ bX) ⊗≫
      𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) =
    (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ uspre.hom ▷ (c ≫ x) ⊗≫
      (l ≫ m' ≫ a₀' ≫ b₀) ◁ ((ε₀.hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ εC.inv) ▷ x) ⊗≫
      (l ≫ m') ◁ ((compNat ainC βC).inv ▷ ((aC'' ≫ aC₂) ≫ x)) ⊗≫
      (l ≫ m' ≫ c'' ≫ aC' ≫ bC) ◁ (εC.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫ x ◁ εX.inv) ⊗≫
      (l ≫ m' ≫ c'') ◁ ((compNat ainX βX).inv ▷ (aX'' ≫ aX₂)) ⊗≫
      (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ εX.hom ⊗≫
      𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) := by
  have SC := stbs_closeB_level_pair (compNat ainC βC) εC
  have SX := stbs_closeB_level_pair (compNat ainX βX) εX
  have KC : (compNat ainC βC).inv =
      (α_ _ _ _).hom ≫ a₀' ◁ βC.inv ≫ (α_ _ _ _).inv ≫ ainC.inv ▷ bC ≫ (α_ _ _ _).hom := by simp [compNat]
  have KX : (compNat ainX βX).inv =
      (α_ _ _ _).hom ≫ aC' ◁ βX.inv ≫ (α_ _ _ _).inv ≫ ainX.inv ▷ bX ≫ (α_ _ _ _).hom := by simp [compNat]
  symm
  rw [H5]
  calc _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ lius.hom ▷ (b₀ ≫ c ≫ x) ⊗≫
          (l ≫ m' ≫ a₀' ≫ b₀) ◁ ((ε₀.inv ≫ ε₀.hom) ▷ (c ≫ x)) ⊗≫
          (l ≫ m' ≫ a₀' ≫ b₀) ◁ ((c ◁ εC.inv) ▷ x) ⊗≫
          (l ≫ m') ◁ ((compNat ainC βC).inv ▷ ((aC'' ≫ aC₂) ≫ x)) ⊗≫
          (l ≫ m' ≫ c'' ≫ aC' ≫ bC) ◁ (εC.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫ x ◁ εX.inv) ⊗≫
          (l ≫ m' ≫ c'') ◁ ((compNat ainX βX).inv ▷ (aX'' ≫ aX₂)) ⊗≫
          (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ εX.hom ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) := by
        bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ lius.hom ▷ (b₀ ≫ c ≫ x) ⊗≫
          (l ≫ m') ◁ (((a₀' ≫ b₀) ◁ (c ◁ εC.inv) ≫ (α_ (a₀' ≫ b₀) c (aC'' ≫ aC₂)).inv ≫
            (compNat ainC βC).inv ▷ (aC'' ≫ aC₂) ≫ (α_ c'' (aC' ≫ bC) (aC'' ≫ aC₂)).hom ≫
            c'' ◁ ((aC' ≫ bC) ◁ εC.hom)) ▷ x) ⊗≫
          (l ≫ m' ≫ c'' ≫ aC' ≫ bC) ◁ ((x ◁ εX.inv)) ⊗≫
          (l ≫ m' ≫ c'') ◁ ((compNat ainX βX).inv ▷ (aX'' ≫ aX₂)) ⊗≫
          (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ εX.hom ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) := by
        rw [Iso.inv_hom_id, id_whiskerRight]; bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ lius.hom ▷ (b₀ ≫ c ≫ x) ⊗≫
          (l ≫ m') ◁ (((a₀' ≫ b₀) ◁ (ρ_ c).hom ≫ (compNat ainC βC).inv ≫ c'' ◁ (ρ_ (aC' ≫ bC)).inv) ▷ x) ⊗≫
          (l ≫ m' ≫ c'') ◁ ((aC' ≫ bC) ◁ (x ◁ εX.inv) ≫ (α_ (aC' ≫ bC) x (aX'' ≫ aX₂)).inv ≫
            (compNat ainX βX).inv ▷ (aX'' ≫ aX₂) ≫ (α_ x'' (aX' ≫ bX) (aX'' ≫ aX₂)).hom ≫
            x'' ◁ ((aX' ≫ bX) ◁ εX.hom)) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) := by
        rw [SC]; bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ lius.hom ▷ (b₀ ≫ c ≫ x) ⊗≫
          (l ≫ m') ◁ (((a₀' ≫ b₀) ◁ (ρ_ c).hom ≫ (compNat ainC βC).inv ≫ c'' ◁ (ρ_ (aC' ≫ bC)).inv) ▷ x) ⊗≫
          (l ≫ m' ≫ c'') ◁ ((aC' ≫ bC) ◁ (ρ_ x).hom ≫ (compNat ainX βX).inv ≫ x'' ◁ (ρ_ (aX' ≫ bX)).inv) ⊗≫
          𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) := by
        rw [SX]
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ lius.hom ▷ (b₀ ≫ c ≫ x) ⊗≫
          (l ≫ m' ≫ a₀') ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m') ◁ (ainC.inv ▷ (bC ≫ x)) ⊗≫
          (l ≫ m' ≫ c'' ≫ aC') ◁ βX.inv ⊗≫ (l ≫ m' ≫ c'') ◁ (ainX.inv ▷ bX) ⊗≫
          𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) := by
        rw [KC, KX]; bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ lius.hom ▷ (b₀ ≫ c ≫ x) ⊗≫
          (l ≫ m' ≫ a₀') ◁ (βC.inv ▷ x) ⊗≫
          (l ≫ m') ◁ (ainC.inv ▷ (bC ≫ x) ≫ (c'' ≫ aC') ◁ βX.inv) ⊗≫
          (l ≫ m' ≫ c'') ◁ (ainX.inv ▷ bX) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) := by
        bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ lius.hom ▷ (b₀ ≫ c ≫ x) ⊗≫
          (l ≫ m' ≫ a₀') ◁ (βC.inv ▷ x) ⊗≫
          (l ≫ m') ◁ ((a₀' ≫ c') ◁ βX.inv ≫ ainC.inv ▷ (x' ≫ bX)) ⊗≫
          (l ≫ m' ≫ c'') ◁ (ainX.inv ▷ bX) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) := by
        rw [whisker_exchange]
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫
          (lius.hom ▷ (b₀ ≫ c ≫ x) ≫ (l ≫ m' ≫ a₀') ◁ (𝟙 (b₀ ≫ c ≫ x) ⊗≫ βC.inv ▷ x ⊗≫ c' ◁ βX.inv ⊗≫ 𝟙 (c' ≫ x' ≫ bX))) ⊗≫
          (l ≫ m') ◁ (ainC.inv ▷ (x' ≫ bX)) ⊗≫
          (l ≫ m' ≫ c'') ◁ (ainX.inv ▷ bX) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) := by
        bicategory
    _ = 𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫
          ((l ≫ m) ◁ (𝟙 (b₀ ≫ c ≫ x) ⊗≫ βC.inv ▷ x ⊗≫ c' ◁ βX.inv ⊗≫ 𝟙 (c' ≫ x' ≫ bX)) ≫ lius.hom ▷ (c' ≫ x' ≫ bX)) ⊗≫
          (l ≫ m') ◁ (ainC.inv ▷ (x' ≫ bX)) ⊗≫
          (l ≫ m' ≫ c'') ◁ (ainX.inv ▷ bX) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) := by
        rw [← whisker_exchange]
    _ = _ := by bicategory

/-- **The strand and E-level core of the closing half of transport (B)** (S4/S5). LEFT: the strand cells of the opened swap (`βY⁻¹`, `βZ⁻¹`,
`Θ`, `βe⁻¹`, `s4b`) then `omegaBotClose`'s `ssf` (`strandShiftFirst`), `bcg` (`botCloseGen`) and `evalTail`'s `et1`, `anE`. RIGHT:
`omegaTopClose`'s `ss2` (`strandShiftSecond`), `tcg` (`topCloseGen`), then `swapTopBlock`'s `βY⁻¹`, `Θ'`, `βψ⁻¹`, `ηE`, `εE⁻¹`, the inverted
`stbs_tgtNat` at the evaluations (counit cells, `βE⁻¹`, `ainE⁻¹`) and `unitSwapTopSuf` (`ε₀`, `βL⁻¹`, `s4b`, `et1`, `ε₀`). Proof: the junction
`H1` (the modification axiom of `Θ` at the one-slot letter, `cyclicShiftBraid_naturality_slotSecond`) turns `βZ⁻¹ ; Θ ; ssf` into `ss2 ; Θ'`
with `βu` left after the shift; the E-level identity `H2` (`braidNat_two_close_three_first_inv`) turns `squarePaste(βu, βe)⁻¹ ; bcg ▷ b_{I,I}`
into `tcg ; βψ⁻¹ ; βE⁻¹ ; βL⁻¹`; the counits `εE⁻¹ ; εE`, `ε₀⁻¹ ; ε₀` cancel, and `stbs_closeB_eval_mate` (`H3`, `H4`) replaces `ηE ; ainE⁻¹ ;
et1 ; ε₀` by `et1 ; anE`. Generic over a bicategory `C`; `κ = cyclicShiftThreeFirstIso` is not here (it cancels in the assembly). -/
theorem stbs_closeB_strand_core
    {D₁ D₂ E₁ E₂ F₁ F₂ G₁ G₂ G₃ G₄ H₁ H₂ H₂' H₃ A₀ A₁ A₂ A₃ : C}
    {bX : D₂ ⟶ D₁} {y : D₁ ⟶ E₁} {y' : D₂ ⟶ E₂} {bY : E₂ ⟶ E₁} {z : E₁ ⟶ F₁} {z' : E₂ ⟶ F₂} {bZ : F₂ ⟶ F₁}
    {P : F₁ ⟶ G₁} {P₂ : F₂ ⟶ G₂} {P₃ : E₁ ⟶ G₃} {P₄ : E₂ ⟶ G₄} {b₃ : G₂ ⟶ G₁} {b₃' : G₄ ⟶ G₃} {u : G₄ ⟶ G₂} {u' : G₃ ⟶ G₁}
    {e : G₁ ⟶ A₃} {e' : G₂ ⟶ A₃} {bII : A₃ ⟶ A₃} {L : A₃ ⟶ A₀}
    {w₁ : G₄ ⟶ H₁} {w₁' : G₃ ⟶ H₂} {bH : H₁ ⟶ H₂} {w₂ : H₁ ⟶ A₁} {w₂' : H₂ ⟶ A₂} {w₃ : A₁ ⟶ A₃} {w₃' : A₂ ⟶ A₃}
    {b₀ : A₁ ⟶ A₂} {a₀ : A₁ ⟶ A₂} {a₀' : A₂ ⟶ A₁} {aE : H₁ ⟶ H₃} {aE' : H₃ ⟶ H₁} {w₂'' : H₃ ⟶ A₂} {aE'' : H₂ ⟶ H₂'} {aE₂ : H₂' ⟶ H₂}
    (βY : y' ≫ bY ≅ bX ≫ y) (βZ : z' ≫ bZ ≅ bY ≫ z) (Θ : bZ ≫ P ≅ P₂ ≫ b₃) (Θ' : bY ≫ P₃ ≅ P₄ ≫ b₃')
    (βe : e' ≫ bII ≅ b₃ ≫ e) (s4b : bII ≫ L ≅ L) (ssf : z' ≫ P₂ ≅ P₄ ≫ u) (ss2 : z ≫ P ≅ P₃ ≫ u')
    (βu : u ≫ b₃ ≅ b₃' ≫ u') (bcg : u ≫ e' ≅ w₁ ≫ w₂ ≫ w₃) (tcg : u' ≫ e ≅ w₁' ≫ w₂' ≫ w₃')
    (βψ : w₁ ≫ bH ≅ b₃' ≫ w₁') (βE : w₂ ≫ b₀ ≅ bH ≫ w₂') (βL : w₃ ≫ bII ≅ b₀ ≫ w₃')
    (η₀ : 𝟙 A₁ ≅ a₀ ≫ a₀') (ε₀ : a₀' ≫ a₀ ≅ 𝟙 A₂) (ηE : 𝟙 H₁ ≅ aE ≫ aE') (εE : aE'' ≫ aE₂ ≅ 𝟙 H₂)
    (anE : w₂ ≫ a₀ ≅ aE ≫ w₂'') (ainE : w₂'' ≫ a₀' ≅ aE' ≫ w₂) (et1 : w₃ ≫ L ≅ a₀ ≫ w₃' ≫ L)
    (H1 : z' ◁ Θ.hom ≫ (compNat ssf βu).hom = (compNat βZ ss2).hom ≫ Θ'.hom ▷ u')
    (H2 : (squarePaste βu βe).inv ≫ bcg.hom ▷ bII = b₃' ◁ tcg.hom ≫ (squarePaste βψ (squarePaste βE βL)).inv)
    (H3 : w₂ ◁ η₀.hom ≫ (compNat anE ainE).hom = (idNat w₂).hom ≫ ηE.hom ▷ w₂)
    (H4 : η₀.hom ▷ a₀ ⊗≫ a₀ ◁ ε₀.hom = (λ_ a₀).hom ≫ (ρ_ a₀).inv) :
    (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫
      (y' ≫ z' ≫ P₂) ◁ (βe.inv ▷ L) ⊗≫ (y' ≫ z' ≫ P₂ ≫ e') ◁ s4b.hom ⊗≫ y' ◁ (ssf.hom ▷ (e' ≫ L)) ⊗≫
      (y' ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫
      𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) =
    (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (bX ≫ y) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫ (bX ≫ y ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫
      βY.inv ▷ (P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁' ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ (bH ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH) ◁ (εE.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH) ◁ ((εE.hom ▷ w₂' ≫ (λ_ w₂').hom ≫ (ρ_ w₂').inv ≫ w₂' ◁ ε₀.inv) ▷ (w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE) ◁ ((compNat ainE βE).inv ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
      𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by
  have SP1 : (squarePaste βu βe).inv =
      (α_ _ _ _).inv ≫ βu.inv ▷ e ≫ (α_ _ _ _).hom ≫ u ◁ βe.inv ≫ (α_ _ _ _).inv := by simp [squarePaste]
  have SP2 : (squarePaste βψ (squarePaste βE βL)).inv =
      (α_ _ _ _).inv ≫ βψ.inv ▷ (w₂' ≫ w₃') ≫ (α_ _ _ _).hom ≫
        w₁ ◁ ((α_ _ _ _).inv ≫ βE.inv ▷ w₃' ≫ (α_ _ _ _).hom ≫ w₂ ◁ βL.inv ≫ (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv := by simp [squarePaste]
  have KE : (compNat ainE βE).inv =
      (α_ _ _ _).hom ≫ aE' ◁ βE.inv ≫ (α_ _ _ _).inv ≫ ainE.inv ▷ b₀ ≫ (α_ _ _ _).hom := by simp [compNat]
  have EM := stbs_closeB_eval_mate η₀ ε₀ ηE anE ainE et1 H3 H4
  -- the normal form
  have hL : (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫
      (y' ≫ z' ≫ P₂) ◁ (βe.inv ▷ L) ⊗≫ (y' ≫ z' ≫ P₂ ≫ e') ◁ s4b.hom ⊗≫ y' ◁ (ssf.hom ▷ (e' ≫ L)) ⊗≫
      (y' ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫
      𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) =
      𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫ y' ◁ (Θ'.hom ▷ (u' ≫ e ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ b₃') ◁ (tcg.hom ▷ L) ⊗≫ (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁) ◁ (βE.inv ▷ (w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ (βL.inv ▷ L) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ w₂ ≫ w₃) ◁ s4b.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫
      (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by
    calc _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ ((z' ≫ P₂) ◁ (βe.inv ▷ L ⊗≫ e' ◁ s4b.hom) ≫ ssf.hom ▷ (e' ≫ L)) ⊗≫
          (y' ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by bicategory
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (ssf.hom ▷ ((b₃ ≫ e) ≫ L) ≫ (P₄ ≫ u) ◁ (βe.inv ▷ L ⊗≫ e' ◁ s4b.hom)) ⊗≫
          (y' ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by rw [whisker_exchange]
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫
          y' ◁ ((z' ◁ Θ.hom ≫ (compNat ssf βu).hom) ▷ (e ≫ L)) ⊗≫
          (y' ≫ P₄) ◁ (βu.inv ▷ (e ≫ L)) ⊗≫ (y' ≫ P₄ ≫ u) ◁ (βe.inv ▷ L) ⊗≫
          (y' ≫ P₄) ◁ ((u ≫ e') ◁ s4b.hom ≫ bcg.hom ▷ L) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by
            rw [compNat_hom]
            calc _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫
                  (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫ y' ◁ (ssf.hom ▷ (b₃ ≫ e ≫ L)) ⊗≫
                  (y' ≫ P₄) ◁ ((βu.hom ≫ βu.inv) ▷ (e ≫ L)) ⊗≫ (y' ≫ P₄ ≫ u) ◁ (βe.inv ▷ L) ⊗≫
                  (y' ≫ P₄ ≫ u ≫ e') ◁ s4b.hom ⊗≫ (y' ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫
                  (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by
                    rw [Iso.hom_inv_id, id_whiskerRight]; bicategory
              _ = _ := by bicategory
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫
          y' ◁ (((compNat βZ ss2).hom ≫ Θ'.hom ▷ u') ▷ (e ≫ L)) ⊗≫
          (y' ≫ P₄) ◁ (βu.inv ▷ (e ≫ L)) ⊗≫ (y' ≫ P₄ ≫ u) ◁ (βe.inv ▷ L) ⊗≫
          (y' ≫ P₄) ◁ (bcg.hom ▷ (bII ≫ L) ≫ (w₁ ≫ w₂ ≫ w₃) ◁ s4b.hom) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by
            rw [H1, whisker_exchange]
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ ((βZ.inv ≫ βZ.hom) ▷ (P ≫ e ≫ L)) ⊗≫
          (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫ y' ◁ (Θ'.hom ▷ (u' ≫ e ≫ L)) ⊗≫
          (y' ≫ P₄) ◁ (((squarePaste βu βe).inv ≫ bcg.hom ▷ bII) ▷ L) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ w₂ ≫ w₃) ◁ s4b.hom ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by
            rw [compNat_hom, SP1]; bicategory
      _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫
          (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫ y' ◁ (Θ'.hom ▷ (u' ≫ e ≫ L)) ⊗≫
          (y' ≫ P₄) ◁ ((b₃' ◁ tcg.hom ≫ (squarePaste βψ (squarePaste βE βL)).inv) ▷ L) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ w₂ ≫ w₃) ◁ s4b.hom ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by
            rw [Iso.inv_hom_id, id_whiskerRight, H2]; bicategory
      _ = _ := by rw [SP2]; bicategory
  have hR : (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (bX ≫ y) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫ (bX ≫ y ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫
      βY.inv ▷ (P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁' ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ (bH ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH) ◁ (εE.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH) ◁ ((εE.hom ▷ w₂' ≫ (λ_ w₂').hom ≫ (ρ_ w₂').inv ≫ w₂' ◁ ε₀.inv) ▷ (w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE) ◁ ((compNat ainE βE).inv ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
      𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) =
      𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫ y' ◁ (Θ'.hom ▷ (u' ≫ e ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ b₃') ◁ (tcg.hom ▷ L) ⊗≫ (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁) ◁ (βE.inv ▷ (w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ (βL.inv ▷ L) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ w₂ ≫ w₃) ◁ s4b.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫
      (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by
    calc _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫
          ((bX ≫ y) ◁ (𝟙 (z ≫ P ≫ e ≫ L) ⊗≫ ss2.hom ▷ (e ≫ L) ⊗≫ P₃ ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 (P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L)) ≫
            βY.inv ▷ (P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (w₁' ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ (bH ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH) ◁ ((εE.inv ≫ εE.hom) ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH ≫ w₂') ◁ (ε₀.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE) ◁ ((compNat ainE βE).inv ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by bicategory
    _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫
          (βY.inv ▷ (z ≫ P ≫ e ≫ L) ≫
            (y' ≫ bY) ◁ (𝟙 (z ≫ P ≫ e ≫ L) ⊗≫ ss2.hom ▷ (e ≫ L) ⊗≫ P₃ ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 (P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L))) ⊗≫
          y' ◁ (Θ'.hom ▷ (w₁' ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ (bH ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH ≫ w₂') ◁ (ε₀.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE) ◁ ((compNat ainE βE).inv ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by rw [← whisker_exchange, Iso.inv_hom_id, id_whiskerRight]; bicategory
    _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ ((bY ≫ P₃) ◁ (tcg.hom ▷ L) ≫ Θ'.hom ▷ ((w₁' ≫ w₂' ≫ w₃') ≫ L)) ⊗≫
          (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ (bH ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE') ◁ ((bH ≫ w₂') ◁ (ε₀.inv ▷ (w₃' ≫ L)) ≫ βE.inv ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE) ◁ (ainE.inv ▷ (b₀ ≫ (a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by rw [KE]; bicategory
    _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ ((u' ≫ e) ≫ L) ≫ (P₄ ≫ b₃') ◁ (tcg.hom ▷ L)) ⊗≫
          (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ (bH ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE') ◁ (βE.inv ▷ (𝟙 A₂ ≫ w₃' ≫ L) ≫ (w₂ ≫ b₀) ◁ (ε₀.inv ▷ (w₃' ≫ L))) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE) ◁ (ainE.inv ▷ (b₀ ≫ (a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by rw [whisker_exchange, whisker_exchange]
    _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u' ≫ e ≫ L)) ⊗≫ (y' ≫ P₄ ≫ b₃') ◁ (tcg.hom ▷ L) ⊗≫
          (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ ((bH ≫ w₂') ≫ (w₃' ≫ L)) ≫ (aE ≫ aE') ◁ (βE.inv ▷ (w₃' ≫ L))) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE) ◁ ((aE' ≫ w₂) ◁ (b₀ ◁ (ε₀.inv ▷ (w₃' ≫ L))) ≫ ainE.inv ▷ (b₀ ≫ (a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by bicategory
    _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u' ≫ e ≫ L)) ⊗≫ (y' ≫ P₄ ≫ b₃') ◁ (tcg.hom ▷ L) ⊗≫
          (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ (𝟙 H₁ ◁ (βE.inv ▷ (w₃' ≫ L)) ≫ ηE.hom ▷ ((w₂ ≫ b₀) ≫ (w₃' ≫ L))) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE) ◁ ((aE' ≫ w₂) ◁ (b₀ ◁ (ε₀.inv ▷ (w₃' ≫ L))) ≫ ainE.inv ▷ (b₀ ≫ (a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by rw [← whisker_exchange]
    _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u' ≫ e ≫ L)) ⊗≫ (y' ≫ P₄ ≫ b₃') ◁ (tcg.hom ▷ L) ⊗≫
          (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ (βE.inv ▷ (w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ ((w₂ ≫ b₀) ≫ (w₃' ≫ L))) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE) ◁ ((aE' ≫ w₂) ◁ (b₀ ◁ (ε₀.inv ▷ (w₃' ≫ L))) ≫ ainE.inv ▷ (b₀ ≫ (a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by bicategory
    _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u' ≫ e ≫ L)) ⊗≫ (y' ≫ P₄ ≫ b₃') ◁ (tcg.hom ▷ L) ⊗≫
          (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ (βE.inv ▷ (w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ ((w₂ ≫ b₀) ≫ (w₃' ≫ L))) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE) ◁ (ainE.inv ▷ (b₀ ≫ 𝟙 A₂ ≫ w₃' ≫ L) ≫ (w₂'' ≫ a₀') ◁ (b₀ ◁ (ε₀.inv ▷ (w₃' ≫ L)))) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by rw [whisker_exchange]
    _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u' ≫ e ≫ L)) ⊗≫ (y' ≫ P₄ ≫ b₃') ◁ (tcg.hom ▷ L) ⊗≫
          (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ (βE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ ((𝟙 (w₂ ≫ b₀ ≫ w₃' ≫ L) ⊗≫ ηE.hom ▷ (w₂ ≫ b₀ ≫ w₃' ≫ L) ⊗≫ aE ◁ (ainE.inv ▷ (b₀ ≫ w₃' ≫ L)) ⊗≫
            𝟙 (aE ≫ w₂'' ≫ a₀' ≫ b₀ ≫ w₃' ≫ L) : w₂ ≫ b₀ ≫ w₃' ≫ L ⟶ aE ≫ w₂'' ≫ a₀' ≫ b₀ ≫ w₃' ≫ L) ⊗≫
            (aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ ((ε₀.inv ≫ ε₀.hom) ▷ (w₃' ≫ L))) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by bicategory
    _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u' ≫ e ≫ L)) ⊗≫ (y' ≫ P₄ ≫ b₃') ◁ (tcg.hom ▷ L) ⊗≫
          (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ (βE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ ((𝟙 w₂ ⊗≫ ηE.hom ▷ w₂ ⊗≫ aE ◁ ainE.inv ⊗≫ 𝟙 (aE ≫ w₂'' ≫ a₀') : w₂ ⟶ aE ≫ w₂'' ≫ a₀') ▷ (b₀ ≫ w₃' ≫ L) ≫
            (aE ≫ w₂'' ≫ a₀') ◁ (𝟙 (b₀ ≫ w₃' ≫ L) ⊗≫ βL.inv ▷ L ⊗≫ w₃ ◁ s4b.hom ⊗≫ 𝟙 (w₃ ≫ L))) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by rw [Iso.inv_hom_id, id_whiskerRight]; bicategory
    _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u' ≫ e ≫ L)) ⊗≫ (y' ≫ P₄ ≫ b₃') ◁ (tcg.hom ▷ L) ⊗≫
          (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ (βE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ (w₂ ◁ (𝟙 (b₀ ≫ w₃' ≫ L) ⊗≫ βL.inv ▷ L ⊗≫ w₃ ◁ s4b.hom ⊗≫ 𝟙 (w₃ ≫ L)) ≫
            (𝟙 w₂ ⊗≫ ηE.hom ▷ w₂ ⊗≫ aE ◁ ainE.inv ⊗≫ 𝟙 (aE ≫ w₂'' ≫ a₀') : w₂ ⟶ aE ≫ w₂'' ≫ a₀') ▷ (w₃ ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
          𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by rw [← whisker_exchange]
    _ = 𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ (y' ≫ bY) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫
          y' ◁ (Θ'.hom ▷ (u' ≫ e ≫ L)) ⊗≫ (y' ≫ P₄ ≫ b₃') ◁ (tcg.hom ▷ L) ⊗≫
          (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ (βE.inv ▷ (w₃' ≫ L)) ⊗≫
          (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ w₂ ≫ w₃) ◁ s4b.hom ⊗≫
          (y' ≫ P₄ ≫ w₁) ◁ (𝟙 (w₂ ≫ w₃ ≫ L) ⊗≫ ηE.hom ▷ (w₂ ≫ w₃ ≫ L) ⊗≫ aE ◁ (ainE.inv ▷ (w₃ ≫ L)) ⊗≫
            (aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (aE ≫ w₂'' ≫ w₃' ≫ L) :
              w₂ ≫ w₃ ≫ L ⟶ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) := by bicategory
    _ = _ := by rw [EM]; bicategory
  rw [hL, hR]


/-! ### The sides of the closing half of (B) as chains of their cells, over a bicategory (`closeA_Lσ` of TB2's `TransportBotCore` is the
first factor: `sigmaOpenTop` has exactly the shape of `sigmaOpenBot`, letter for letter) -/

/-- The left side's second factor, `omegaBotClose ≫ omegaBotRebracketFront ≫ omegaBotRebracketBack` on the opened word of `Ψ^{bot}_3`: the
renesting `lius`, `ainC⁻¹`, `ainX⁻¹` (`renestGen`), then `strandShiftFirst`, `botCloseGen`, `evalTail`'s two cells, then the (w5) strand cells as one
iso `κ = cyclicShiftThreeFirstIso` (SB's `tail_hom`). -/
def closeB_Lω {A₀ A₁ A₂ A₃ A₄ B₂ B₃ D₂ D₃ E₂ F₂ G₂ G₄ H₁ H₃ : C}
    {l : A₀ ⟶ A₄} {m' : A₄ ⟶ A₁} {m : A₄ ⟶ A₂} {a₀' : A₁ ⟶ A₂} {a₀ : A₂ ⟶ A₁} {c' : A₂ ⟶ B₂} {c'' : A₁ ⟶ B₃} {aC' : B₃ ⟶ B₂}
    {x' : B₂ ⟶ D₂} {x'' : B₃ ⟶ D₃} {aX' : D₃ ⟶ D₂} {y' : D₂ ⟶ E₂} {z' : E₂ ⟶ F₂} {P₂ : F₂ ⟶ G₂} {P₄ : E₂ ⟶ G₄} {u : G₄ ⟶ G₂}
    {e' : G₂ ⟶ A₃} {L : A₃ ⟶ A₀} {w₁ : G₄ ⟶ H₁} {w₂ : H₁ ⟶ A₂} {w₃ : A₂ ⟶ A₃} {w₃' : A₁ ⟶ A₃} {aE : H₁ ⟶ H₃} {w₂'' : H₃ ⟶ A₁} {T₁ : D₃ ⟶ H₃}
    (lius : l ≫ m ≅ l ≫ m' ≫ a₀') (ainC : c'' ≫ aC' ≅ a₀' ≫ c') (ainX : x'' ≫ aX' ≅ aC' ≫ x')
    (ssf : z' ≫ P₂ ≅ P₄ ≫ u) (bcg : u ≫ e' ≅ w₁ ≫ w₂ ≫ w₃) (et1 : w₃ ≫ L ≅ a₀ ≫ w₃' ≫ L) (anE : w₂ ≫ a₀ ≅ aE ≫ w₂'')
    (κ : aX' ≫ y' ≫ P₄ ≫ w₁ ≫ aE ≅ T₁) :
    l ≫ m ≫ c' ≫ x' ≫ y' ≫ z' ≫ P₂ ≫ e' ≫ L ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L :=
  𝟙 (l ≫ m ≫ c' ≫ x' ≫ y' ≫ z' ≫ P₂ ≫ e' ≫ L) ⊗≫ lius.hom ▷ (c' ≫ x' ≫ y' ≫ z' ≫ P₂ ≫ e' ≫ L) ⊗≫
    (l ≫ m') ◁ (ainC.inv ▷ (x' ≫ y' ≫ z' ≫ P₂ ≫ e' ≫ L)) ⊗≫ (l ≫ m' ≫ c'') ◁ (ainX.inv ▷ (y' ≫ z' ≫ P₂ ≫ e' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ y') ◁ (ssf.hom ▷ (e' ≫ L)) ⊗≫ (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ y' ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'') ◁ (κ.hom ▷ (w₂'' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L)

/-- The right side's first factor, `omegaTopClose` on the opened word of `Ψ^{top}_1`: `strandShiftSecond` and `topCloseGen` whiskered; its target
is `Φ_3^{[1]}` with `cyclicShiftThree` as the one letter `(y ≫ P₃ ≫ w₁')`. -/
def closeB_Rclose {A₀ A₁ A₃ A₄ B₁ D₁ E₁ F₁ G₁ G₃ H₂ : C}
    {z : E₁ ⟶ F₁} {P : F₁ ⟶ G₁} {P₃ : E₁ ⟶ G₃} {u' : G₃ ⟶ G₁} {e : G₁ ⟶ A₃} {w₁' : G₃ ⟶ H₂} {w₂' : H₂ ⟶ A₁} {w₃' : A₁ ⟶ A₃}
    (l : A₀ ⟶ A₄) (m' : A₄ ⟶ A₁) (c : A₁ ⟶ B₁) (x : B₁ ⟶ D₁) (y : D₁ ⟶ E₁) (L : A₃ ⟶ A₀)
    (ss2 : z ≫ P ≅ P₃ ≫ u') (tcg : u' ≫ e ≅ w₁' ≫ w₂' ≫ w₃') :
    l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ l ≫ m' ≫ c ≫ x ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L :=
  𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (l ≫ m' ≫ c ≫ x ≫ y) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫
    (l ≫ m' ≫ c ≫ x ≫ y ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 (l ≫ m' ≫ c ≫ x ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L)

/-- The right side's last factor, `stbs_swapTopIntrinsic` as the chain of its cells: `unitSwapTopPre`, the two inverted `stbs_tgtNat` at the
coevaluations and the boxes (each: the counit cells, then `compNat ain β` inverted under the tail `a• ⊙ a`), the seven cells of `swapTopBlock`
(`κ` whole), the inverted `stbs_tgtNat` at the evaluations, the five cells of `unitSwapTopSuf`. -/
def closeB_Rswap {A₀ A₁ A₂ A₃ A₄ B₁ B₁' B₂ B₃ D₁ D₁' D₂ D₃ E₁ E₂ G₃ G₄ H₁ H₂ H₂' H₃ : C}
    {l : A₀ ⟶ A₄} {m' : A₄ ⟶ A₁} {b₀ : A₂ ⟶ A₁} {a₀' : A₁ ⟶ A₂} {a₀ : A₂ ⟶ A₁}
    {c : A₁ ⟶ B₁} {c' : A₂ ⟶ B₂} {c'' : A₁ ⟶ B₃} {bC : B₂ ⟶ B₁} {aC' : B₃ ⟶ B₂} {aC'' : B₁ ⟶ B₁'} {aC₂ : B₁' ⟶ B₁}
    {x : B₁ ⟶ D₁} {x' : B₂ ⟶ D₂} {x'' : B₃ ⟶ D₃} {bX : D₂ ⟶ D₁} {aX' : D₃ ⟶ D₂} {aX'' : D₁ ⟶ D₁'} {aX₂ : D₁' ⟶ D₁}
    {y : D₁ ⟶ E₁} {y' : D₂ ⟶ E₂} {bY : E₂ ⟶ E₁} {P₃ : E₁ ⟶ G₃} {P₄ : E₂ ⟶ G₄} {b₃' : G₄ ⟶ G₃}
    {w₁ : G₄ ⟶ H₁} {w₁' : G₃ ⟶ H₂} {bH : H₁ ⟶ H₂} {w₂ : H₁ ⟶ A₂} {w₂' : H₂ ⟶ A₁} {w₃ : A₂ ⟶ A₃} {w₃' : A₁ ⟶ A₃} {bII : A₃ ⟶ A₃} {L : A₃ ⟶ A₀}
    {aE : H₁ ⟶ H₃} {aE' : H₃ ⟶ H₁} {w₂'' : H₃ ⟶ A₁} {aE'' : H₂ ⟶ H₂'} {aE₂ : H₂' ⟶ H₂} {T₁ : D₃ ⟶ H₃}
    (uspre : l ≫ m' ≅ l ≫ m' ≫ ((a₀' ≫ b₀ ≫ a₀') ≫ a₀))
    (ε₀ : a₀' ≫ a₀ ≅ 𝟙 A₁) (εC : aC'' ≫ aC₂ ≅ 𝟙 B₁) (εX : aX'' ≫ aX₂ ≅ 𝟙 D₁) (εE : aE'' ≫ aE₂ ≅ 𝟙 H₂) (ηE : 𝟙 H₁ ≅ aE ≫ aE')
    (βC : c' ≫ bC ≅ b₀ ≫ c) (ainC : c'' ≫ aC' ≅ a₀' ≫ c') (βX : x' ≫ bX ≅ bC ≫ x) (ainX : x'' ≫ aX' ≅ aC' ≫ x')
    (βY : y' ≫ bY ≅ bX ≫ y) (Θ' : bY ≫ P₃ ≅ P₄ ≫ b₃') (βψ : w₁ ≫ bH ≅ b₃' ≫ w₁') (κ : aX' ≫ y' ≫ P₄ ≫ w₁ ≫ aE ≅ T₁)
    (βE : w₂ ≫ b₀ ≅ bH ≫ w₂') (ainE : w₂'' ≫ a₀' ≅ aE' ≫ w₂) (βL : w₃ ≫ bII ≅ b₀ ≫ w₃') (s4b : bII ≫ L ≅ L)
    (et1 : w₃ ≫ L ≅ a₀ ≫ w₃' ≫ L) :
    l ≫ m' ≫ c ≫ x ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L :=
  𝟙 (l ≫ m' ≫ c ≫ x ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) ⊗≫ uspre.hom ▷ (c ≫ x ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) ⊗≫
    (l ≫ m' ≫ a₀' ≫ b₀) ◁ ((ε₀.hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ εC.inv) ▷ (x ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
    (l ≫ m') ◁ ((compNat ainC βC).inv ▷ ((aC'' ≫ aC₂) ≫ x ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ aC' ≫ bC) ◁ ((εC.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫ x ◁ εX.inv) ▷ ((y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'') ◁ ((compNat ainX βX).inv ▷ ((aX'' ≫ aX₂) ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ ((εX.hom ▷ (y ≫ P₃ ≫ w₁')) ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ aX') ◁ ((βY.inv ▷ (P₃ ≫ w₁')) ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ y') ◁ ((Θ'.hom ▷ w₁') ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ y' ≫ P₄ ≫ w₁) ◁ ((ηE.hom ▷ bH) ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'') ◁ ((κ.hom ▷ (aE' ≫ bH)) ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ aE' ≫ bH) ◁ (εE.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ aE' ≫ bH) ◁ ((εE.hom ▷ w₂' ≫ (λ_ w₂').hom ≫ (ρ_ w₂').inv ≫ w₂' ◁ ε₀.inv) ▷ (w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ T₁) ◁ ((compNat ainE βE).inv ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
    (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L)

/-- **The generic core of the closing half of transport (B)** (`lem_three_block_swaps_transport_top`, S4-S7 over a bicategory `C`, the letters
variables): `σ_open ; omegaBotClose ; RebracketFront ; RebracketBack` (left) equals `omegaTopClose ; T^{top}` (right), each written as the
`⊗≫`-chain of its whiskered cells in the order of the landed definitions (`closeA_Lσ` of TB2's `TransportBotCore` for `σ_open`, whose shape
is the same; `closeB_Lω`, `closeB_Rclose`, `closeB_Rswap`), with `κ = cyclicShiftThreeFirstIso` the (w5) cells of the rebracketing and the strand
skeleton inside `swapTopBlock`. Hypotheses: the strand junction `H1` (`cyclicShiftBraid_naturality_slotSecond`), the E-level `H2`
(`braidNat_two_close_three_first_inv`), the unit's modification axiom at the evaluations `H3` (`assocUnit_isModif`), the left triangle `H4` of
`a ⊣ a•` at `(I,I,I)`, and `unitSwapTopPre` as `σpre ; lius ; ε₀⁻¹` (`H5`). Proof: the renesting cells pass the strand cells and `κ` passes the
E-cells (one `whisker_exchange` each); `stbs_closeB_prefix_core` and `stbs_closeB_strand_core`. Source: the node (the agent's lemma on
Figure `fig:shadow_isomorphism_assoc`, `iterated_traces.tex` l. 1111). -/
theorem stbs_closeB_core
    {A₀ A₁ A₂ A₃ A₄ B₁ B₁' B₂ B₃ D₁ D₁' D₂ D₃ E₁ E₂ F₁ F₂ G₁ G₂ G₃ G₄ H₁ H₂ H₂' H₃ : C}
    {l : A₀ ⟶ A₄} {m' : A₄ ⟶ A₁} {m : A₄ ⟶ A₂} {b₀ : A₂ ⟶ A₁} {a₀' : A₁ ⟶ A₂} {a₀ : A₂ ⟶ A₁}
    {c : A₁ ⟶ B₁} {c' : A₂ ⟶ B₂} {c'' : A₁ ⟶ B₃} {bC : B₂ ⟶ B₁} {aC' : B₃ ⟶ B₂} {aC'' : B₁ ⟶ B₁'} {aC₂ : B₁' ⟶ B₁}
    {x : B₁ ⟶ D₁} {x' : B₂ ⟶ D₂} {x'' : B₃ ⟶ D₃} {bX : D₂ ⟶ D₁} {aX' : D₃ ⟶ D₂} {aX'' : D₁ ⟶ D₁'} {aX₂ : D₁' ⟶ D₁}
    {y : D₁ ⟶ E₁} {y' : D₂ ⟶ E₂} {bY : E₂ ⟶ E₁} {z : E₁ ⟶ F₁} {z' : E₂ ⟶ F₂} {bZ : F₂ ⟶ F₁}
    {P : F₁ ⟶ G₁} {P₂ : F₂ ⟶ G₂} {P₃ : E₁ ⟶ G₃} {P₄ : E₂ ⟶ G₄} {b₃ : G₂ ⟶ G₁} {b₃' : G₄ ⟶ G₃} {u : G₄ ⟶ G₂} {u' : G₃ ⟶ G₁}
    {e : G₁ ⟶ A₃} {e' : G₂ ⟶ A₃} {bII : A₃ ⟶ A₃} {L : A₃ ⟶ A₀}
    {w₁ : G₄ ⟶ H₁} {w₁' : G₃ ⟶ H₂} {bH : H₁ ⟶ H₂} {w₂ : H₁ ⟶ A₂} {w₂' : H₂ ⟶ A₁} {w₃ : A₂ ⟶ A₃} {w₃' : A₁ ⟶ A₃}
    {aE : H₁ ⟶ H₃} {aE' : H₃ ⟶ H₁} {w₂'' : H₃ ⟶ A₁} {aE'' : H₂ ⟶ H₂'} {aE₂ : H₂' ⟶ H₂} {T₁ : D₃ ⟶ H₃}
    (σpre : l ≫ m' ≅ l ≫ m ≫ b₀) (lius : l ≫ m ≅ l ≫ m' ≫ a₀') (uspre : l ≫ m' ≅ l ≫ m' ≫ ((a₀' ≫ b₀ ≫ a₀') ≫ a₀))
    (η₀ : 𝟙 A₂ ≅ a₀ ≫ a₀') (ε₀ : a₀' ≫ a₀ ≅ 𝟙 A₁) (εC : aC'' ≫ aC₂ ≅ 𝟙 B₁) (εX : aX'' ≫ aX₂ ≅ 𝟙 D₁) (εE : aE'' ≫ aE₂ ≅ 𝟙 H₂)
    (ηE : 𝟙 H₁ ≅ aE ≫ aE')
    (βC : c' ≫ bC ≅ b₀ ≫ c) (ainC : c'' ≫ aC' ≅ a₀' ≫ c') (βX : x' ≫ bX ≅ bC ≫ x) (ainX : x'' ≫ aX' ≅ aC' ≫ x')
    (βY : y' ≫ bY ≅ bX ≫ y) (βZ : z' ≫ bZ ≅ bY ≫ z) (Θ : bZ ≫ P ≅ P₂ ≫ b₃) (Θ' : bY ≫ P₃ ≅ P₄ ≫ b₃')
    (βe : e' ≫ bII ≅ b₃ ≫ e) (s4b : bII ≫ L ≅ L) (ssf : z' ≫ P₂ ≅ P₄ ≫ u) (ss2 : z ≫ P ≅ P₃ ≫ u') (βu : u ≫ b₃ ≅ b₃' ≫ u')
    (bcg : u ≫ e' ≅ w₁ ≫ w₂ ≫ w₃) (tcg : u' ≫ e ≅ w₁' ≫ w₂' ≫ w₃') (βψ : w₁ ≫ bH ≅ b₃' ≫ w₁') (βE : w₂ ≫ b₀ ≅ bH ≫ w₂')
    (βL : w₃ ≫ bII ≅ b₀ ≫ w₃') (anE : w₂ ≫ a₀ ≅ aE ≫ w₂'') (ainE : w₂'' ≫ a₀' ≅ aE' ≫ w₂) (et1 : w₃ ≫ L ≅ a₀ ≫ w₃' ≫ L)
    (κ : aX' ≫ y' ≫ P₄ ≫ w₁ ≫ aE ≅ T₁)
    (H1 : z' ◁ Θ.hom ≫ (compNat ssf βu).hom = (compNat βZ ss2).hom ≫ Θ'.hom ▷ u')
    (H2 : (squarePaste βu βe).inv ≫ bcg.hom ▷ bII = b₃' ◁ tcg.hom ≫ (squarePaste βψ (squarePaste βE βL)).inv)
    (H3 : w₂ ◁ η₀.hom ≫ (compNat anE ainE).hom = (idNat w₂).hom ≫ ηE.hom ▷ w₂)
    (H4 : η₀.hom ▷ a₀ ⊗≫ a₀ ◁ ε₀.hom = (λ_ a₀).hom ≫ (ρ_ a₀).inv)
    (H5 : uspre.hom = 𝟙 _ ⊗≫ σpre.hom ⊗≫ lius.hom ▷ b₀ ⊗≫ (l ≫ m' ≫ a₀' ≫ b₀) ◁ ε₀.inv ⊗≫ 𝟙 _) :
    closeA_Lσ σpre βC βX βY βZ Θ βe s4b ≫ closeB_Lω lius ainC ainX ssf bcg et1 anE κ =
      closeB_Rclose l m' c x y L ss2 tcg ≫
        closeB_Rswap uspre ε₀ εC εX εE ηE βC ainC βX ainX βY Θ' βψ κ βE ainE βL s4b et1 := by
  have PC := stbs_closeB_prefix_core σpre lius uspre ε₀ εC εX βC ainC βX ainX H5
  have SC := stbs_closeB_strand_core βY βZ Θ Θ' βe s4b ssf ss2 βu bcg tcg βψ βE βL η₀ ε₀ ηE εE anE ainE et1 H1 H2 H3 H4
  have hL : closeA_Lσ σpre βC βX βY βZ Θ βe s4b ≫ closeB_Lω lius ainC ainX ssf bcg et1 anE κ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ uspre.hom ▷ (c ≫ x) ⊗≫
      (l ≫ m' ≫ a₀' ≫ b₀) ◁ ((ε₀.hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ εC.inv) ▷ x) ⊗≫
      (l ≫ m') ◁ ((compNat ainC βC).inv ▷ ((aC'' ≫ aC₂) ≫ x)) ⊗≫
      (l ≫ m' ≫ c'' ≫ aC' ≫ bC) ◁ (εC.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫ x ◁ εX.inv) ⊗≫
      (l ≫ m' ≫ c'') ◁ ((compNat ainX βX).inv ▷ (aX'' ≫ aX₂)) ⊗≫
      (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ εX.hom ⊗≫
      𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ▷ (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (l ≫ m' ≫ c'' ≫ x'' ≫ aX') ◁ (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (bX ≫ y) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫ (bX ≫ y ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫
      βY.inv ▷ (P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁' ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ (bH ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH) ◁ (εE.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH) ◁ ((εE.hom ▷ w₂' ≫ (λ_ w₂').hom ≫ (ρ_ w₂').inv ≫ w₂' ◁ ε₀.inv) ▷ (w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE) ◁ ((compNat ainE βE).inv ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
      𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ (l ≫ m' ≫ c'' ≫ x'') ◁ (κ.hom ▷ (w₂'' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L) := by
    unfold closeA_Lσ closeB_Lω
    calc _ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m ≫ c') ◁ βX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c' ≫ x' ≫ bX) ▷ (y ≫ z ≫ P ≫ e ≫ L) ⊗≫
          ((l ≫ m ≫ c' ≫ x') ◁ (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫ (y' ≫ z' ≫ P₂) ◁ (βe.inv ▷ L) ⊗≫ (y' ≫ z' ≫ P₂ ≫ e') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ z' ≫ P₂ ≫ e' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ z' ≫ P₂ ≫ e' ≫ L) ≫ (𝟙 (l ≫ m ≫ c' ≫ x') ⊗≫ lius.hom ▷ (c' ≫ x') ⊗≫ (l ≫ m') ◁ (ainC.inv ▷ x') ⊗≫ (l ≫ m' ≫ c'') ◁ ainX.inv ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX') : l ≫ m ≫ c' ≫ x' ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ aX') ▷ (y' ≫ z' ≫ P₂ ≫ e' ≫ L)) ⊗≫
          (l ≫ m' ≫ c'' ≫ x'' ≫ aX') ◁ (𝟙 (y' ≫ z' ≫ P₂ ≫ e' ≫ L) ⊗≫ y' ◁ (ssf.hom ▷ (e' ≫ L)) ⊗≫ (y' ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : y' ≫ z' ≫ P₂ ≫ e' ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ (l ≫ m' ≫ c'' ≫ x'') ◁ (κ.hom ▷ (w₂'' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L) := by bicategory
      _ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m ≫ c') ◁ βX.inv ⊗≫ 𝟙 (l ≫ m ≫ c' ≫ x' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m ≫ c' ≫ x' ≫ bX) ▷ (y ≫ z ≫ P ≫ e ≫ L) ⊗≫
          ((𝟙 (l ≫ m ≫ c' ≫ x') ⊗≫ lius.hom ▷ (c' ≫ x') ⊗≫ (l ≫ m') ◁ (ainC.inv ▷ x') ⊗≫ (l ≫ m' ≫ c'') ◁ ainX.inv ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX') : l ≫ m ≫ c' ≫ x' ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ aX') ▷ (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ≫ (l ≫ m' ≫ c'' ≫ x'' ≫ aX') ◁ (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫ (y' ≫ z' ≫ P₂) ◁ (βe.inv ▷ L) ⊗≫ (y' ≫ z' ≫ P₂ ≫ e') ◁ s4b.hom ⊗≫ 𝟙 (y' ≫ z' ≫ P₂ ≫ e' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ z' ≫ P₂ ≫ e' ≫ L)) ⊗≫
          (l ≫ m' ≫ c'' ≫ x'' ≫ aX') ◁ (𝟙 (y' ≫ z' ≫ P₂ ≫ e' ≫ L) ⊗≫ y' ◁ (ssf.hom ▷ (e' ≫ L)) ⊗≫ (y' ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : y' ≫ z' ≫ P₂ ≫ e' ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ (l ≫ m' ≫ c'' ≫ x'') ◁ (κ.hom ▷ (w₂'' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L) := by rw [← whisker_exchange]
      _ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ σpre.hom ▷ (c ≫ x) ⊗≫ (l ≫ m) ◁ (βC.inv ▷ x) ⊗≫ (l ≫ m ≫ c') ◁ βX.inv ⊗≫
      lius.hom ▷ (c' ≫ x' ≫ bX) ⊗≫ (l ≫ m') ◁ (ainC.inv ▷ (x' ≫ bX)) ⊗≫ (l ≫ m' ≫ c'') ◁ (ainX.inv ▷ bX) ⊗≫
      𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ▷ (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (l ≫ m' ≫ c'' ≫ x'' ≫ aX') ◁ (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ βY.inv ▷ (z ≫ P ≫ e ≫ L) ⊗≫ y' ◁ (βZ.inv ▷ (P ≫ e ≫ L)) ⊗≫ (y' ≫ z') ◁ (Θ.hom ▷ (e ≫ L)) ⊗≫
      (y' ≫ z' ≫ P₂) ◁ (βe.inv ▷ L) ⊗≫ (y' ≫ z' ≫ P₂ ≫ e') ◁ s4b.hom ⊗≫ y' ◁ (ssf.hom ▷ (e' ≫ L)) ⊗≫
      (y' ≫ P₄) ◁ (bcg.hom ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ w₂) ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (anE.hom ▷ (w₃' ≫ L)) ⊗≫
      𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ (l ≫ m' ≫ c'' ≫ x'') ◁ (κ.hom ▷ (w₂'' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L) := by bicategory
      _ = _ := by rw [PC, SC]
  have hR : closeB_Rclose l m' c x y L ss2 tcg ≫
        closeB_Rswap uspre ε₀ εC εX εE ηE βC ainC βX ainX βY Θ' βψ κ βE ainE βL s4b et1 = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ uspre.hom ▷ (c ≫ x) ⊗≫
      (l ≫ m' ≫ a₀' ≫ b₀) ◁ ((ε₀.hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ εC.inv) ▷ x) ⊗≫
      (l ≫ m') ◁ ((compNat ainC βC).inv ▷ ((aC'' ≫ aC₂) ≫ x)) ⊗≫
      (l ≫ m' ≫ c'' ≫ aC' ≫ bC) ◁ (εC.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫ x ◁ εX.inv) ⊗≫
      (l ≫ m' ≫ c'') ◁ ((compNat ainX βX).inv ▷ (aX'' ≫ aX₂)) ⊗≫
      (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ εX.hom ⊗≫
      𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ▷ (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (l ≫ m' ≫ c'' ≫ x'' ≫ aX') ◁ (𝟙 (bX ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (bX ≫ y) ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫ (bX ≫ y ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫
      βY.inv ▷ (P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁' ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ (bH ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH) ◁ (εE.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH) ◁ ((εE.hom ▷ w₂' ≫ (λ_ w₂').hom ≫ (ρ_ w₂').inv ≫ w₂' ◁ ε₀.inv) ▷ (w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE) ◁ ((compNat ainE βE).inv ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫
      (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ a₀') ◁ et1.hom ⊗≫ (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'') ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫
      𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) : bX ≫ y ≫ z ≫ P ≫ e ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ w₂'' ≫ w₃' ≫ L) ⊗≫ (l ≫ m' ≫ c'' ≫ x'') ◁ (κ.hom ▷ (w₂'' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L) := by
    unfold closeB_Rclose closeB_Rswap
    calc _ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ ((l ≫ m' ≫ c ≫ x) ◁ (𝟙 (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ y ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫ (y ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 ((y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) : y ≫ z ≫ P ≫ e ≫ L ⟶ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) ≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ uspre.hom ▷ (c ≫ x) ⊗≫
      (l ≫ m' ≫ a₀' ≫ b₀) ◁ ((ε₀.hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ εC.inv) ▷ x) ⊗≫
      (l ≫ m') ◁ ((compNat ainC βC).inv ▷ ((aC'' ≫ aC₂) ≫ x)) ⊗≫
      (l ≫ m' ≫ c'' ≫ aC' ≫ bC) ◁ (εC.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫ x ◁ εX.inv) ⊗≫
      (l ≫ m' ≫ c'') ◁ ((compNat ainX βX).inv ▷ (aX'' ≫ aX₂)) ⊗≫
      (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ εX.hom ⊗≫
      𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ▷ ((y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
          (l ≫ m' ≫ c'' ≫ x'' ≫ aX') ◁ (𝟙 (bX ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) ⊗≫ βY.inv ▷ (P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁' ≫ w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ (bH ≫ w₂' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) : bX ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) ⊗≫
          (l ≫ m' ≫ c'' ≫ x'') ◁ (κ.hom ▷ (aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) ≫ T₁ ◁ (𝟙 (aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) ⊗≫ (aE' ≫ bH) ◁ (εE.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (aE' ≫ bH) ◁ ((εE.hom ▷ w₂' ≫ (λ_ w₂').hom ≫ (ρ_ w₂').inv ≫ w₂' ◁ ε₀.inv) ▷ (w₃' ≫ L)) ⊗≫ (compNat ainE βE).inv ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L) ⊗≫ (w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ (w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫ (w₂'' ≫ a₀') ◁ et1.hom ⊗≫ w₂'' ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (w₂'' ≫ w₃' ≫ L) : aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L ⟶ w₂'' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L) := by bicategory
      _ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ ((𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ uspre.hom ▷ (c ≫ x) ⊗≫
      (l ≫ m' ≫ a₀' ≫ b₀) ◁ ((ε₀.hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ εC.inv) ▷ x) ⊗≫
      (l ≫ m') ◁ ((compNat ainC βC).inv ▷ ((aC'' ≫ aC₂) ≫ x)) ⊗≫
      (l ≫ m' ≫ c'' ≫ aC' ≫ bC) ◁ (εC.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫ x ◁ εX.inv) ⊗≫
      (l ≫ m' ≫ c'') ◁ ((compNat ainX βX).inv ▷ (aX'' ≫ aX₂)) ⊗≫
      (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ εX.hom ⊗≫
      𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ▷ (y ≫ z ≫ P ≫ e ≫ L) ≫ (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ (𝟙 (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ y ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫ (y ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 ((y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) : y ≫ z ≫ P ≫ e ≫ L ⟶ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L)) ⊗≫
          (l ≫ m' ≫ c'' ≫ x'' ≫ aX') ◁ (𝟙 (bX ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) ⊗≫ βY.inv ▷ (P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁' ≫ w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ (bH ≫ w₂' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) : bX ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) ⊗≫
          (l ≫ m' ≫ c'' ≫ x'') ◁ (κ.hom ▷ (aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) ≫ T₁ ◁ (𝟙 (aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) ⊗≫ (aE' ≫ bH) ◁ (εE.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (aE' ≫ bH) ◁ ((εE.hom ▷ w₂' ≫ (λ_ w₂').hom ≫ (ρ_ w₂').inv ≫ w₂' ◁ ε₀.inv) ▷ (w₃' ≫ L)) ⊗≫ (compNat ainE βE).inv ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L) ⊗≫ (w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ (w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫ (w₂'' ≫ a₀') ◁ et1.hom ⊗≫ w₂'' ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (w₂'' ≫ w₃' ≫ L) : aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L ⟶ w₂'' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L) := by rw [whisker_exchange]
      _ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ uspre.hom ▷ (c ≫ x) ⊗≫
      (l ≫ m' ≫ a₀' ≫ b₀) ◁ ((ε₀.hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ εC.inv) ▷ x) ⊗≫
      (l ≫ m') ◁ ((compNat ainC βC).inv ▷ ((aC'' ≫ aC₂) ≫ x)) ⊗≫
      (l ≫ m' ≫ c'' ≫ aC' ≫ bC) ◁ (εC.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫ x ◁ εX.inv) ⊗≫
      (l ≫ m' ≫ c'') ◁ ((compNat ainX βX).inv ▷ (aX'' ≫ aX₂)) ⊗≫
      (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ εX.hom ⊗≫
      𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ▷ (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ (𝟙 (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ y ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫ (y ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 ((y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) : y ≫ z ≫ P ≫ e ≫ L ⟶ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) ⊗≫
          (l ≫ m' ≫ c'' ≫ x'' ≫ aX') ◁ (𝟙 (bX ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) ⊗≫ βY.inv ▷ (P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁' ≫ w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ (bH ≫ w₂' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) : bX ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) ⊗≫
          (l ≫ m' ≫ c'' ≫ x'') ◁ (κ.hom ▷ (aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) ≫ T₁ ◁ (𝟙 (aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) ⊗≫ (aE' ≫ bH) ◁ (εE.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (aE' ≫ bH) ◁ ((εE.hom ▷ w₂' ≫ (λ_ w₂').hom ≫ (ρ_ w₂').inv ≫ w₂' ◁ ε₀.inv) ▷ (w₃' ≫ L)) ⊗≫ (compNat ainE βE).inv ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L) ⊗≫ (w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ (w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫ (w₂'' ≫ a₀') ◁ et1.hom ⊗≫ w₂'' ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (w₂'' ≫ w₃' ≫ L) : aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L ⟶ w₂'' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L) := by bicategory
      _ = 𝟙 (l ≫ m' ≫ c ≫ x ≫ y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (𝟙 (l ≫ m' ≫ c ≫ x) ⊗≫ uspre.hom ▷ (c ≫ x) ⊗≫
      (l ≫ m' ≫ a₀' ≫ b₀) ◁ ((ε₀.hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv ≫ c ◁ εC.inv) ▷ x) ⊗≫
      (l ≫ m') ◁ ((compNat ainC βC).inv ▷ ((aC'' ≫ aC₂) ≫ x)) ⊗≫
      (l ≫ m' ≫ c'' ≫ aC' ≫ bC) ◁ (εC.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫ x ◁ εX.inv) ⊗≫
      (l ≫ m' ≫ c'') ◁ ((compNat ainX βX).inv ▷ (aX'' ≫ aX₂)) ⊗≫
      (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ εX.hom ⊗≫
      𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) : l ≫ m' ≫ c ≫ x ⟶ l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ▷ (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ (l ≫ m' ≫ c'' ≫ x'' ≫ aX' ≫ bX) ◁ (𝟙 (y ≫ z ≫ P ≫ e ≫ L) ⊗≫ y ◁ (ss2.hom ▷ (e ≫ L)) ⊗≫ (y ≫ P₃) ◁ (tcg.hom ▷ L) ⊗≫ 𝟙 ((y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) : y ≫ z ≫ P ≫ e ≫ L ⟶ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) ⊗≫
          (l ≫ m' ≫ c'' ≫ x'' ≫ aX') ◁ (𝟙 (bX ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L) ⊗≫ βY.inv ▷ (P₃ ≫ w₁' ≫ w₂' ≫ w₃' ≫ L) ⊗≫ y' ◁ (Θ'.hom ▷ (w₁' ≫ w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄) ◁ (βψ.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (y' ≫ P₄ ≫ w₁) ◁ (ηE.hom ▷ (bH ≫ w₂' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) : bX ≫ (y ≫ P₃ ≫ w₁') ≫ w₂' ≫ w₃' ≫ L ⟶ y' ≫ P₄ ≫ w₁ ≫ aE ≫ aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) ⊗≫
          (l ≫ m' ≫ c'' ≫ x'') ◁ ((aX' ≫ y' ≫ P₄ ≫ w₁ ≫ aE) ◁ (𝟙 (aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L) ⊗≫ (aE' ≫ bH) ◁ (εE.inv ▷ (w₂' ≫ w₃' ≫ L)) ⊗≫ (aE' ≫ bH) ◁ ((εE.hom ▷ w₂' ≫ (λ_ w₂').hom ≫ (ρ_ w₂').inv ≫ w₂' ◁ ε₀.inv) ▷ (w₃' ≫ L)) ⊗≫ (compNat ainE βE).inv ▷ ((a₀' ≫ a₀) ≫ w₃' ≫ L) ⊗≫ (w₂'' ≫ a₀' ≫ b₀) ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ (w₂'' ≫ a₀') ◁ (βL.inv ▷ L) ⊗≫ (w₂'' ≫ a₀' ≫ w₃) ◁ s4b.hom ⊗≫ (w₂'' ≫ a₀') ◁ et1.hom ⊗≫ w₂'' ◁ (ε₀.hom ▷ (w₃' ≫ L)) ⊗≫ 𝟙 (w₂'' ≫ w₃' ≫ L) : aE' ≫ bH ≫ w₂' ≫ w₃' ≫ L ⟶ w₂'' ≫ w₃' ≫ L) ≫ κ.hom ▷ (w₂'' ≫ w₃' ≫ L)) ⊗≫ 𝟙 (l ≫ m' ≫ c'' ≫ x'' ≫ T₁ ≫ w₂'' ≫ w₃' ≫ L) := by rw [← whisker_exchange]
      _ = _ := by bicategory
  rw [hL, hR]

end ClosingCoreB

end Cattrace.ShadowDatum
