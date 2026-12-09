import Cattrace.Paper.ThreeBlockOpeningsS7.SplitsFrames

/-! # `Cattrace.Paper.ThreeBlockOpeningsS7.SplitsFramesPrime`: the S-opened split of `L1` and the pair splits in the post-pull frame (G2 lead hand a698)

After a229's phase A′ (`s7_merge_L1L2`, `s7_pull_L7 … L10`, module `…S7.PhaseAPrime`) the left word carries the single letter
`u ◁ ((interchanger dP.coev K').inv ▷ T)` with `K'` the S-opened slot word (`s7_split_L1'`'s argument, §7a/§7b) — `u = lunitInv I`, `T` the word after
`C_P`'s block as printed. The three lemmas below are the goal-frame twins of the landed `s7_split_L1'`, `s7_split_boxPair`, `s7_split_coevPair`
(`…S7.Splits`), GENERIC in the outer frame `u`, `T` (so they fire on whatever the print spells there), letters in the flattened style of PLAN.md §8.10;
the rewrite form is `(lemma …).eq` (`CastWord₂.eq`/`CastWord₃.eq` below; PLAN.md §10 ARB2, a4ed's MISSING rows). -/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Eq
variable {B : Type u} [Bicategory.{w, v} B]

/-- A two-letter cast word as a rewrite equation (its own casts). -/
theorem CastWord₂.eq {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} (h : CastWord₂ θ L₁ L₂) :
    θ = eqToHom h.choose ≫ L₁ ≫ eqToHom h.choose_spec.choose ≫ L₂ ≫ eqToHom h.choose_spec.choose_spec.choose :=
  h.choose_spec.choose_spec.choose_spec

/-- A three-letter cast word as a rewrite equation (its own casts). -/
theorem CastWord₃.eq {X Y : B} {f g : X ⟶ Y} {θ : f ⟶ g} {a₁ b₁ a₂ b₂ a₃ b₃ : X ⟶ Y} {L₁ : a₁ ⟶ b₁} {L₂ : a₂ ⟶ b₂} {L₃ : a₃ ⟶ b₃}
    (h : CastWord₃ θ L₁ L₂ L₃) :
    θ = eqToHom h.choose ≫ L₁ ≫ eqToHom h.choose_spec.choose ≫ L₂ ≫ eqToHom h.choose_spec.choose_spec.choose ≫ L₃ ≫
      eqToHom h.choose_spec.choose_spec.choose_spec.choose :=
  h.choose_spec.choose_spec.choose_spec.choose_spec

end Eq

namespace ShadowDatum

open MonoidalBicategory BraidedMonoidalBicategory

section Left
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {R S P : B}
  (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P) (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **L1′ split in the post-pull frame** `u ◁ (Σ_{C'_P, K'}⁻¹ ▷ T)`: the three letters `b · [box pair] · [coev pair]` (§7a), generic in `u`, `T`. -/
theorem s7_split_L1'_frame {A : B} (u : A ⟶ unitObj B ⊗ unitObj B) {Z : B} (T : (P ⊗ dP.dual) ⊗ (P ⊗ dR.dual) ⟶ Z) :
    CastWord₃
      (u ◁ ((interchanger dP.coev (lunitInv (unitObj B) ≫ (dS.coev ⊗ₘ dR.coev) ≫ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫
        assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
        (runit P ⊗ₘ 𝟙 dR.dual))).inv ▷ T))
      (u ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
        (𝟙 (unitObj B) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ◁ (𝟙 (unitObj B) ⊗ₘ assocInv (P ⊗ dS.dual) S dR.dual) ◁
        (𝟙 (unitObj B) ⊗ₘ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual)) ◁
        ((interchanger dP.coev ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual)).inv ▷ ((𝟙 (P ⊗ dP.dual) ⊗ₘ (runit P ⊗ₘ 𝟙 dR.dual)) ≫ T)))
      (u ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
        ((interchanger dP.coev ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).inv ▷
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit P ⊗ₘ 𝟙 dR.dual))) ≫ T)))
      (u ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
        ((interchanger dP.coev (dS.coev ⊗ₘ dR.coev)).inv ▷
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫
            (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ T))) := by
  have W := ((s7_split_L1' dR dS dP M N).whiskerRight T).whiskerLeft u
  refine ((W.congr₁ ?_).congr₂ ?_).congr₃ ?_
  · exact ((s7_pushR₅ _ _ _ _ _ _ _).trans
      ((((((s7_pushRR _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _).whiskerLeft _)).whiskerLeft u
  · exact ((s7_pushR₂ _ _ _ _).trans (((s7_pushRR _ _ _).whiskerLeft _).whiskerLeft _)).whiskerLeft u
  · exact ((s7_pushR₁ _ _ _).trans ((s7_pushRR _ _ _).whiskerLeft _)).whiskerLeft u

/-- **The box pair in the post-pull frame**: the second letter of `s7_split_L1'_frame` is `d · a` (§7a), generic in `u`, `T`. -/
theorem s7_split_boxPair_frame {A : B} (u : A ⟶ unitObj B ⊗ unitObj B) {Z : B} (T : (P ⊗ dP.dual) ⊗ (P ⊗ dR.dual) ⟶ Z) :
    CastWord₂
      (u ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
        ((interchanger dP.coev ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).inv ▷
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit P ⊗ₘ 𝟙 dR.dual))) ≫ T)))
      (u ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
        (𝟙 (unitObj B) ⊗ₘ ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))) ◁
        ((interchanger dP.coev (𝟙 (P ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))).inv ▷
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit P ⊗ₘ 𝟙 dR.dual))) ≫ T)))
      (u ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ dR.coev)) ◁
        ((interchanger dP.coev ((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ 𝟙 (R ⊗ dR.dual))).inv ▷
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (P ⊗ dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual))) ≫
            (𝟙 (P ⊗ dP.dual) ⊗ₘ (assocInv (P ⊗ dS.dual) S dR.dual ≫ (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫
            (runit P ⊗ₘ 𝟙 dR.dual))) ≫ T))) := by
  refine (((((((s7_split_boxPair dR dS dP M N).whiskerRight _).whiskerLeft _).whiskerLeft _).whiskerLeft u).congr_left ?_).congr_right ?_)
  · exact (((s7_pushR₁ _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft u
  · exact (((s7_pushRR _ _ _).whiskerLeft _).whiskerLeft _).whiskerLeft u

/-- **The coevaluation pair in the post-pull frame**: the third letter of `s7_split_L1'_frame` is `e · c` (§7a), generic in `u`, `T`. -/
theorem s7_split_coevPair_frame {A : B} (u : A ⟶ unitObj B ⊗ unitObj B) {Z : B} (T : (P ⊗ dP.dual) ⊗ (P ⊗ dR.dual) ⟶ Z) :
    CastWord₂
      (u ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
        ((interchanger dP.coev (dS.coev ⊗ₘ dR.coev)).inv ▷
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫
            (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ T)))
      (u ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁ (𝟙 (unitObj B) ⊗ₘ (dS.coev ⊗ₘ 𝟙 (unitObj B))) ◁
        ((interchanger dP.coev (𝟙 (S ⊗ dS.dual) ⊗ₘ dR.coev)).inv ▷
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫
            (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ T)))
      (u ◁ (𝟙 (unitObj B) ⊗ₘ lunitInv (unitObj B)) ◁
        ((interchanger dP.coev (dS.coev ⊗ₘ 𝟙 (unitObj B))).inv ▷
          ((𝟙 (P ⊗ dP.dual) ⊗ₘ (𝟙 (S ⊗ dS.dual) ⊗ₘ dR.coev)) ≫
            (𝟙 (P ⊗ dP.dual) ⊗ₘ (((N ⊗ₘ 𝟙 dS.dual) ⊗ₘ (M ⊗ₘ 𝟙 dR.dual)) ≫ assocInv (P ⊗ dS.dual) S dR.dual ≫
            (assoc P dS.dual S ⊗ₘ 𝟙 dR.dual) ≫ ((𝟙 P ⊗ₘ dS.ev) ⊗ₘ 𝟙 dR.dual) ≫ (runit P ⊗ₘ 𝟙 dR.dual))) ≫ T))) := by
  refine ((((((s7_split_coevPair dR dS dP).whiskerRight _).whiskerLeft _).whiskerLeft u).congr_left ?_).congr_right ?_)
  · exact ((s7_pushR₁ _ _ _).whiskerLeft _).whiskerLeft u
  · exact ((s7_pushRR _ _ _).whiskerLeft _).whiskerLeft u

/-! The rewrite equations for the assembly are `(s7_split_L1'_frame dR dS dP M N u T).eq`, `(s7_split_boxPair_frame dR dS dP M N u T).eq`,
`(s7_split_coevPair_frame dR dS dP M N u T).eq` (`CastWord₃.eq`, `CastWord₂.eq` above): `θ = eqToHom _ ≫ L₁ ≫ eqToHom _ ≫ … ≫ eqToHom _`, usable by `rw`. -/

end Left

end ShadowDatum

end Cattrace
