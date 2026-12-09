import Cattrace.Paper.ThreeBlockOpeningsS7.Splits
import Cattrace.Paper.ThreeBlockOpeningsS7.Slides

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7.SplitsFrames`: the LEFT splits in the goal's frames (G2 lead hand a698)

The bare splits of `…S7.Splits` (`s7_split_L1`, `s7_split_L11`, `s7_split_L12`) applied to the atoms `L1`, `L11`, `L12` of the S7 goal
(`lean/.sandbox/G3/threeblock/S7_ATOMS.md`, `S7_statement.txt`) in their verbatim goal frames: the atom is first the bare letter
(Letters module: `k3_castWord₁` after the re-conjugation `s7_reconj_assocInv` of `…S7.Slides`; `blockInterchange_castWord₁`;
`unitBlockMerge_castWord₁`), then the split word, then every letter is brought to the form `u₁ ◁ … ◁ uₘ ◁ (Λ ▷ V)` with ONE right
whisker (`s7_pushR₁ … s7_pushR₆`: `(u ◁ θ) ▷ V = u ◁ (θ ▷ V)` and `(θ ▷ r) ▷ V = θ ▷ (r ≫ V)` up to casts, `B` strict). The letter texts
are the ones published in `threeblock_s7/PLAN.md` §7. -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Push
variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- `(u ◁ θ) ▷ V = u ◁ (θ ▷ V)` up to casts. -/
theorem s7_pushR₁ {X Y Z W : B} (u : X ⟶ Y) {f g : Y ⟶ Z} (θ : f ⟶ g) (V : Z ⟶ W) :
    CastWord₁ ((u ◁ θ) ▷ V) (u ◁ (θ ▷ V)) :=
  CastWord₁.whiskerLeft_whiskerRight u θ V

theorem s7_pushR₂ {X₁ X₂ Y Z W : B} (u₁ : X₁ ⟶ X₂) (u₂ : X₂ ⟶ Y) {f g : Y ⟶ Z} (θ : f ⟶ g) (V : Z ⟶ W) :
    CastWord₁ ((u₁ ◁ (u₂ ◁ θ)) ▷ V) (u₁ ◁ (u₂ ◁ (θ ▷ V))) :=
  (s7_pushR₁ u₁ _ V).trans ((s7_pushR₁ u₂ θ V).whiskerLeft u₁)

theorem s7_pushR₃ {X₁ X₂ X₃ Y Z W : B} (u₁ : X₁ ⟶ X₂) (u₂ : X₂ ⟶ X₃) (u₃ : X₃ ⟶ Y) {f g : Y ⟶ Z} (θ : f ⟶ g) (V : Z ⟶ W) :
    CastWord₁ ((u₁ ◁ (u₂ ◁ (u₃ ◁ θ))) ▷ V) (u₁ ◁ (u₂ ◁ (u₃ ◁ (θ ▷ V)))) :=
  (s7_pushR₁ u₁ _ V).trans ((s7_pushR₂ u₂ u₃ θ V).whiskerLeft u₁)

theorem s7_pushR₄ {X₁ X₂ X₃ X₄ Y Z W : B} (u₁ : X₁ ⟶ X₂) (u₂ : X₂ ⟶ X₃) (u₃ : X₃ ⟶ X₄) (u₄ : X₄ ⟶ Y) {f g : Y ⟶ Z} (θ : f ⟶ g)
    (V : Z ⟶ W) :
    CastWord₁ ((u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ θ)))) ▷ V) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (θ ▷ V))))) :=
  (s7_pushR₁ u₁ _ V).trans ((s7_pushR₃ u₂ u₃ u₄ θ V).whiskerLeft u₁)

theorem s7_pushR₅ {X₁ X₂ X₃ X₄ X₅ Y Z W : B} (u₁ : X₁ ⟶ X₂) (u₂ : X₂ ⟶ X₃) (u₃ : X₃ ⟶ X₄) (u₄ : X₄ ⟶ X₅) (u₅ : X₅ ⟶ Y)
    {f g : Y ⟶ Z} (θ : f ⟶ g) (V : Z ⟶ W) :
    CastWord₁ ((u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ θ))))) ▷ V) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (θ ▷ V)))))) :=
  (s7_pushR₁ u₁ _ V).trans ((s7_pushR₄ u₂ u₃ u₄ u₅ θ V).whiskerLeft u₁)

theorem s7_pushR₆ {X₁ X₂ X₃ X₄ X₅ X₆ Y Z W : B} (u₁ : X₁ ⟶ X₂) (u₂ : X₂ ⟶ X₃) (u₃ : X₃ ⟶ X₄) (u₄ : X₄ ⟶ X₅) (u₅ : X₅ ⟶ X₆)
    (u₆ : X₆ ⟶ Y) {f g : Y ⟶ Z} (θ : f ⟶ g) (V : Z ⟶ W) :
    CastWord₁ ((u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (u₆ ◁ θ)))))) ▷ V) (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ (u₆ ◁ (θ ▷ V))))))) :=
  (s7_pushR₁ u₁ _ V).trans ((s7_pushR₅ u₂ u₃ u₄ u₅ u₆ θ V).whiskerLeft u₁)

/-- `(θ ▷ r) ▷ V = θ ▷ (r ≫ V)` up to casts. -/
theorem s7_pushRR {X Y Z W : B} {f g : X ⟶ Y} (θ : f ⟶ g) (r : Y ⟶ Z) (V : Z ⟶ W) :
    CastWord₁ ((θ ▷ r) ▷ V) (θ ▷ (r ≫ V)) :=
  CastWord₁.whiskerRight_comp' θ r V

end Push

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Left
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The atom `L1` in its goal frame is the bare letter `Σ_{C'_P, (M ⊙ T_S ⊙ N) ⊗ U_{R'}}⁻¹` under `dR.coev ◁ (L^•_R ⊗ U) ◁ a_{I,R,R'} ◁ (− ▷ (a^•_{P⊗P',P,R'} ≫ REST₁))`. -/
theorem s7_letter_L1_frame :
    CastWord₁
      (dR.coev ◁
        (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁
          (dR.k3 dP (M ≫ dS.T ≫ N)).hom ▷
            ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
              ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))
      (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ assoc (unitObj B) R dR.dual ◁
        ((interchanger dP.coev ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)).inv ▷
          (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) := by
  -- the atom as the conjugated letter
  have h₁ : CastWord₁ (dR.k3 dP (M ≫ dS.T ≫ N)).hom
      ((assoc (unitObj B) R dR.dual ◁ (interchanger dP.coev ((M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual)).inv) ▷
        assocInv (P ⊗ dP.dual) P dR.dual) :=
    (s7_reconj_assocInv _).trans (((k3_castWord₁ dR dP (M ≫ dS.T ≫ N)).whiskerLeft _).whiskerRight _)
  -- the right whisker pushed inside, the two right whiskers merged
  exact (((h₁.whiskerRight _).trans ((s7_pushRR _ _ _).trans (s7_pushR₁ _ _ _))).whiskerLeft _).whiskerLeft _

/-- **L1 split in the goal frame**: the four letters `a b c d` (PLAN.md §7). -/
theorem s7_split_L1_frame :
    CastWord₄
      (dR.coev ◁
        (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁
          (dR.k3 dP (M ≫ dS.T ≫ N)).hom ▷
            ((assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
              ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))
      -- a = Σ(C'_P, N ⊗ U)⁻¹
      (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ assoc (unitObj B) R dR.dual ◁
        (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (unitObj B) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ◁
        (𝟙 (unitObj B) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (unitObj B) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
        (𝟙 (unitObj B) ⊗ₘ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (unitObj B) ⊗ₘ (runit S ⊗ₘ 𝟙 dR.dual)) ◁
        ((interchanger dP.coev (N ⊗ₘ 𝟙 dR.dual)).inv ▷
          (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))
      -- b = Σ(C'_P, (U_S ⊗ E'_S) ⊗ U)⁻¹
      (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ assoc (unitObj B) R dR.dual ◁
        (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (unitObj B) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ◁
        (𝟙 (unitObj B) ⊗ₘ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (unitObj B) ⊗ₘ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
        ((interchanger dP.coev ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)).inv ▷
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫
            assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))
      -- c = Σ(C'_P, (C'_S ⊗ U_S) ⊗ U)⁻¹
      (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ assoc (unitObj B) R dR.dual ◁
        (𝟙 (unitObj B) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ◁ (𝟙 (unitObj B) ⊗ₘ (lunitInv S ⊗ₘ 𝟙 dR.dual)) ◁
        ((interchanger dP.coev ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual)).inv ▷
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫
            (N ⊗ₘ 𝟙 dR.dual))) ≫
            assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)))
      -- d = Σ(C'_P, M ⊗ U)⁻¹
      (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ assoc (unitObj B) R dR.dual ◁
        ((interchanger dP.coev (M ⊗ₘ 𝟙 dR.dual)).inv ▷
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ ((lunitInv S ⊗ₘ 𝟙 dR.dual) ≫ ((dS.coev ⊗ₘ 𝟙 S) ⊗ₘ 𝟙 dR.dual) ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ⊗ₘ 𝟙 dR.dual))) ≫
            assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) := by
  refine (s7_letter_L1_frame dR dS dP M N Q).trans_castWord₄ ?_
  have W := (((s7_split_L1 dR dS dP M N).whiskerRight
    (assocInv (P ⊗ dP.dual) P dR.dual ≫ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
      ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev)).whiskerLeft
    (assoc (unitObj B) R dR.dual)).whiskerLeft (lunitInv R ⊗ₘ 𝟙 dR.dual) |>.whiskerLeft dR.coev
  refine (((W.congr₁ ?_).congr₂ ?_).congr₃ ?_).congr₄ ?_
  · exact (((s7_pushR₆ _ _ _ _ _ _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _
  · exact ((((s7_pushR₄ _ _ _ _ _ _).trans
      (((((s7_pushRR _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _)).whiskerLeft _).whiskerLeft _).whiskerLeft _
  · exact ((((s7_pushR₂ _ _ _ _).trans (((s7_pushRR _ _ _).whiskerLeft _).whiskerLeft _)).whiskerLeft _).whiskerLeft _).whiskerLeft _
  · exact (((s7_pushRR _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **L11 split in the goal frame**: the one letter `l` (PLAN.md §7a). -/
theorem s7_split_L11_frame :
    CastWord₁
      (lunitInv (unitObj B) ◁
        (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
          (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
            (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁
              (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
                (blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (dS.blockClose P ⊗ₘ 𝟙 dR.dual)).hom ▷
                  (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))
      (lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
        (𝟙 (P ⊗ dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
        (𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
        ((interchanger (Q ⊗ₘ 𝟙 dP.dual) ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)).inv ▷
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) := by
  have h : CastWord₁ ((blockInterchange (Q ⊗ₘ 𝟙 dP.dual) (dS.blockClose P ⊗ₘ 𝟙 dR.dual)).hom ▷
      (cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))
      ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
        ((interchanger (Q ⊗ₘ 𝟙 dP.dual) ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)).inv ▷
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)) ≫ cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) :=
    (((blockInterchange_castWord₁ _ _).trans (s7_split_L11 dR dS dP Q)).whiskerRight _).trans
      ((s7_pushR₁ _ _ _).trans ((s7_pushRR _ _ _).whiskerLeft _))
  exact ((((h.whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- **L12 split in the goal frame**: the two letters `m₂ · m₁` (PLAN.md §7a). -/
theorem s7_split_L12_frame :
    CastWord₂
      (lunitInv (unitObj B) ◁
        (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
          (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
            (unitBlockMerge (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual)).hom ▷
              ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫
                (𝟙 (R ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual) ≫
                  cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))
      (lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
        (𝟙 (P ⊗ dP.dual) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁
        ((interchanger (Q ⊗ₘ 𝟙 dP.dual) (𝟙 (P ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).inv ▷
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual) ≫
            cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))))
      (lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
        ((interchanger (Q ⊗ₘ 𝟙 dP.dual) ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))).inv ▷
          ((𝟙 (R ⊗ dP.dual) ⊗ₘ (𝟙 (P ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
            (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual) ≫
            cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) := by
  have W := ((unitBlockMerge_castWord₁ _ _).trans_castWord₂ (s7_split_L12 dR dS dP M N Q)).whiskerRight
    ((𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ≫ (𝟙 (R ⊗ dP.dual) ⊗ₘ dS.blockClose P ⊗ₘ 𝟙 dR.dual) ≫
      cyclicShift R dR.dual P dP.dual ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))
  have W' := (W.congr_left (s7_pushR₁ _ _ _)).congr_right (s7_pushRR _ _ _)
  exact ((W'.whiskerLeft _).whiskerLeft _).whiskerLeft _

/-! ### The remaining non-slot atoms as letters in the goal's frames (OQ5): L2, L3, L13 (unsplit), R1, R2, R5 -/

/-- `L2 = (unitBlockMerge dP.coev dR.coev).hom` is the letter `Σ_{C'_P, C'_R}⁻¹` in the same frame. -/
theorem s7_letter_L2_frame :
    CastWord₁
      (lunitInv (unitObj B) ◁
        (unitBlockMerge dP.coev dR.coev).hom ▷
          (assocInv (P ⊗ dP.dual) R dR.dual ≫
            ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual) ≫
              (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
                  (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))
      (lunitInv (unitObj B) ◁
        ((interchanger dP.coev dR.coev).inv ▷
          (assocInv (P ⊗ dP.dual) R dR.dual ≫
            ((𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N) ⊗ₘ 𝟙 dR.dual) ≫
              (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ≫
                ((𝟙 P ⊗ₘ dP.ev) ⊗ₘ 𝟙 dR.dual) ≫
                  (runit P ⊗ₘ 𝟙 dR.dual) ≫ (Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) :=
  ((unitBlockMerge_castWord₁ _ _).whiskerRight _).whiskerLeft _

/-- `L3 = (dR.k10 dP Q).hom` is the letter `Σ_{Q, E'_P ⊗ U_{R'}}⁻¹` under `… ◁ a_{P,P'⊗P,R'} ◁ (− ▷ (a^•_{R,I,R'} ≫ …))`. -/
theorem s7_letter_L3_frame :
    CastWord₁
      (lunitInv (unitObj B) ◁
        (dP.coev ⊗ₘ dR.coev) ◁
          (𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ◁
            assocInv (P ⊗ dP.dual) P dR.dual ◁
              (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ◁
                (dR.k10 dP Q).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))
      (lunitInv (unitObj B) ◁ (dP.coev ⊗ₘ dR.coev) ◁ (𝟙 (P ⊗ dP.dual) ⊗ₘ M ≫ dS.T ≫ N ⊗ₘ 𝟙 dR.dual) ◁
        assocInv (P ⊗ dP.dual) P dR.dual ◁ (assoc P dP.dual P ⊗ₘ 𝟙 dR.dual) ◁ assoc P (dP.dual ⊗ P) dR.dual ◁
        ((interchanger Q (dP.ev ⊗ₘ 𝟙 dR.dual)).inv ▷
          (assocInv R (unitObj B) dR.dual ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) := by
  have h₁ : CastWord₁ (dR.k10 dP Q).hom
      ((assoc P (dP.dual ⊗ P) dR.dual ◁ (interchanger Q (dP.ev ⊗ₘ 𝟙 dR.dual)).inv) ▷ assocInv R (unitObj B) dR.dual) :=
    (s7_reconj_assocInv _).trans (((k10_castWord₁ dR dP Q).whiskerLeft _).whiskerRight _)
  have h₂ : CastWord₁ ((dR.k10 dP Q).hom ▷ ((runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))
      (assoc P (dP.dual ⊗ P) dR.dual ◁ ((interchanger Q (dP.ev ⊗ₘ 𝟙 dR.dual)).inv ▷
        (assocInv R (unitObj B) dR.dual ≫ (runit R ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) :=
    (h₁.whiskerRight _).trans ((s7_pushRR _ _ _).trans (s7_pushR₁ _ _ _))
  exact ((((h₂.whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- `L13 = (tensorIdCompLeft dR.ev (U_{P'} ⊗ blockClose_S P) dP.ev).hom` is the letter `Σ_{E'_R, U_{P'} ⊗ blockClose_S P}⁻¹` (unsplit, a229's twin)
under `… ◁ (− ▷ ((U_I ⊗ E'_P) ≫ lunit I))`. -/
theorem s7_letter_L13_frame :
    CastWord₁
      (lunitInv (unitObj B) ◁
        (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
          (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
            ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁
              (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
                cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
                  (tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ dS.blockClose P) dP.ev).hom ▷ lunit (unitObj B))
      (lunitInv (unitObj B) ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (dP.coev ⊗ₘ dS.coev ⊗ₘ dR.coev) ◁
        ((Q ⊗ₘ 𝟙 dP.dual) ⊗ₘ (N ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁ (𝟙 (R ⊗ dP.dual) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
        cyclicShift R dR.dual ((P ⊗ dS.dual) ⊗ S) dP.dual ◁
        ((interchanger dR.ev (𝟙 dP.dual ⊗ₘ dS.blockClose P)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ dP.ev) ≫ lunit (unitObj B)))) := by
  have h : CastWord₁ ((tensorIdCompLeft dR.ev (𝟙 dP.dual ⊗ₘ dS.blockClose P) dP.ev).hom ▷ lunit (unitObj B))
      ((interchanger dR.ev (𝟙 dP.dual ⊗ₘ dS.blockClose P)).inv ▷ ((𝟙 (unitObj B) ⊗ₘ dP.ev) ≫ lunit (unitObj B))) :=
    ((tensorIdCompLeft_castWord₁ _ _ _).whiskerRight _).trans (s7_pushRR _ _ _)
  exact (((((h.whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

/-- `R1 = (dR.k3 dS M).hom` is the letter `Σ_{C'_S, M ⊗ U_{R'}}⁻¹` under `dR.coev ◁ (L^•_R ⊗ U) ◁ a_{I,R,R'} ◁ (− ▷ (a^•_{S⊗S',S,R'} ≫ …))`. -/
theorem s7_letter_R1_frame :
    CastWord₁
      (dR.coev ◁
        (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁
          (dR.k3 dS M).hom ▷
            ((assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
              ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
                (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))
      (dR.coev ◁ (lunitInv R ⊗ₘ 𝟙 dR.dual) ◁ assoc (unitObj B) R dR.dual ◁
        ((interchanger dS.coev (M ⊗ₘ 𝟙 dR.dual)).inv ▷
          (assocInv (S ⊗ dS.dual) S dR.dual ≫ (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
            ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
              (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) := by
  have h₁ : CastWord₁ (dR.k3 dS M).hom
      ((assoc (unitObj B) R dR.dual ◁ (interchanger dS.coev (M ⊗ₘ 𝟙 dR.dual)).inv) ▷ assocInv (S ⊗ dS.dual) S dR.dual) :=
    (s7_reconj_assocInv _).trans (((k3_castWord₁ dR dS M).whiskerLeft _).whiskerRight _)
  exact (((h₁.whiskerRight _).trans ((s7_pushRR _ _ _).trans (s7_pushR₁ _ _ _))).whiskerLeft _).whiskerLeft _

/-- `R2 = (unitBlockMerge dS.coev dR.coev).hom` is the letter `Σ_{C'_S, C'_R}⁻¹` in the same frame. -/
theorem s7_letter_R2_frame :
    CastWord₁
      (lunitInv (unitObj B) ◁
        (unitBlockMerge dS.coev dR.coev).hom ▷
          (assocInv (S ⊗ dS.dual) R dR.dual ≫
            ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
              (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
                  (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))
      (lunitInv (unitObj B) ◁
        ((interchanger dS.coev dR.coev).inv ▷
          (assocInv (S ⊗ dS.dual) R dR.dual ≫
            ((𝟙 (S ⊗ dS.dual) ⊗ₘ M) ⊗ₘ 𝟙 dR.dual) ≫
              (assoc S dS.dual S ⊗ₘ 𝟙 dR.dual) ≫
                ((𝟙 S ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
                  (runit S ⊗ₘ 𝟙 dR.dual) ≫ (N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dR.dual) ≫ braid R dR.dual ≫ dR.ev))) :=
  ((unitBlockMerge_castWord₁ _ _).whiskerRight _).whiskerLeft _

/-- `R5 = (unitBlockMerge dR.ev dS.ev).hom` is the letter `Σ_{E'_R, E'_S}⁻¹` in the same frame. -/
theorem s7_letter_R5_frame :
    CastWord₁
      (lunitInv (unitObj B) ◁
        (dS.coev ⊗ₘ dR.coev) ◁
          ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁
            assocInv (R ⊗ dS.dual) S dR.dual ◁
              braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁
                assocInv dR.dual (R ⊗ dS.dual) S ◁
                  (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁
                    assoc (dR.dual ⊗ R) dS.dual S ◁
                      (unitBlockMerge dR.ev dS.ev).hom ▷ runit (unitObj B))
      (lunitInv (unitObj B) ◁ (dS.coev ⊗ₘ dR.coev) ◁ ((N ≫ dP.T ≫ Q ⊗ₘ 𝟙 dS.dual) ⊗ₘ M ⊗ₘ 𝟙 dR.dual) ◁
        assocInv (R ⊗ dS.dual) S dR.dual ◁ braid ((R ⊗ dS.dual) ⊗ S) dR.dual ◁ assocInv dR.dual (R ⊗ dS.dual) S ◁
        (assocInv dR.dual R dS.dual ⊗ₘ 𝟙 S) ◁ assoc (dR.dual ⊗ R) dS.dual S ◁
        ((interchanger dR.ev dS.ev).inv ▷ runit (unitObj B))) :=
  (((((((((unitBlockMerge_castWord₁ _ _).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _

end Left

end ShadowDatum

end Cattrace
