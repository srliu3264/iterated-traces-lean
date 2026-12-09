import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1SigmaDict
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockSwapsCompose.G1CoreA
import Cattrace.Bicategory.Monoidal.ShadowThreeBlockCasts
import Cattrace.Paper.ThreeBlockCyclicShiftCompatCasts
import Cattrace.Bicategory.Monoidal.NecklaceCasts.Tactic
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Basic
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Tensorator
import Cattrace.Bicategory.Monoidal.QuasistrictInterchangerLaws

/-!
# Transport (A), the lower identity (G1, lem_shadow_three_block_swaps_compose_lower)

The E-level half of `σ^{bot}_1 ; ω^{top}_2 = ω^{bot}_1 ; T^{bot}_1` (node steps S2, S4, S6): the swap's cell (s4) at
`(E'_S, E'_R)` followed by `ω^{top}_2`'s `tensorIdCompLeft` at `(E'_S, U ⊗ f')` is the pseudonaturality cell of the
braiding at the compound letter `(U_{R'} ⊗ f') ⊙ E'_R` (`stbs_lowA_join`, by GM2 `blockInterchange_comp_left_hom` and the
braid slide (F') of the interchanger); the closing `closeOpen dR dP` crosses that cell by the 2-cell naturality of the
braiding (`braidNat_natural_inv`); the compound cell at its target `a• ⊙ (a• ⊗ U) ⊙ a ⊙ (E'_R ⊗ E'_P) ⊙ L_I` splits into
the pseudonaturality cell at `(E'_S, E'_R ⊗ E'_P)` of `T^{bot}_1` between casts (`stbs_lowA_split`: GM2 four times, the
interchangers at the cast letters `a•`, `a• ⊗ U`, `a`, `L_I` are casts). `stbs_lowerA_core` assembles these over an
arbitrary strict bicategory; `stbs_lowerA` is the instance in the shape `G1CoreA.stbs_glue` needs.
-/
universe w v u
open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Generic
variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- Nested right whiskering flattened: `(η ▷ f) ▷ g = cast ≫ η ▷ (f ≫ g) ≫ cast` (strict bicategory). -/
theorem stbs_wr_assoc {a b c d : C} {h h' : a ⟶ b} (η : h ⟶ h') (f : b ⟶ c) (g : c ⟶ d) :
    (η ▷ f) ▷ g = eqToHom (Bicategory.Strict.assoc h f g) ≫ η ▷ (f ≫ g) ≫ eqToHom (Bicategory.Strict.assoc h' f g).symm := by
  simp only [whiskerRight_comp, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans, Category.comp_id]

omit [Bicategory.Strict C] in
/-- Two atoms in contexts that are equal as 1-cells: the two chains agree. -/
theorem stbs_two {a c c' d d' z : C} {C₁ C₁' : a ⟶ c} {g₁ g₂ : c ⟶ d} (A : g₁ ⟶ g₂) {s₁ : d ⟶ z}
    {C₂ C₂' : a ⟶ c'} {h₁ h₂ : c' ⟶ d'} (Bt : h₁ ⟶ h₂) {s₂ s₂' : d' ⟶ z}
    (hC₁ : C₁ = C₁') (hC₂ : C₂ = C₂') (hs₂ : s₂ = s₂') {W₀ Φ : a ⟶ z}
    (e₀ : W₀ = C₁ ≫ (g₁ ≫ s₁)) (e₁ : C₁ ≫ (g₂ ≫ s₁) = C₂ ≫ (h₁ ≫ s₂)) (e₂ : C₂ ≫ (h₂ ≫ s₂) = Φ)
    (e₀' : W₀ = C₁' ≫ (g₁ ≫ s₁)) (e₁' : C₁' ≫ (g₂ ≫ s₁) = C₂' ≫ (h₁ ≫ s₂')) (e₂' : C₂' ≫ (h₂ ≫ s₂') = Φ) :
    eqToHom e₀ ≫ C₁ ◁ (A ▷ s₁) ≫ eqToHom e₁ ≫ C₂ ◁ (Bt ▷ s₂) ≫ eqToHom e₂ =
      eqToHom e₀' ≫ C₁' ◁ (A ▷ s₁) ≫ eqToHom e₁' ≫ C₂' ◁ (Bt ▷ s₂') ≫ eqToHom e₂' := by
  subst hC₁ hC₂ hs₂; rfl

omit [Bicategory.Strict C] in
/-- One atom in contexts equal as 1-cells. -/
theorem stbs_one {a c d z : C} {C₁ C₁' : a ⟶ c} {g₁ g₂ : c ⟶ d} (A : g₁ ⟶ g₂) {s₁ s₁' : d ⟶ z}
    (hC₁ : C₁ = C₁') (hs₁ : s₁ = s₁') {W₀ Φ : a ⟶ z}
    (e₀ : W₀ = C₁ ≫ (g₁ ≫ s₁)) (e₁ : C₁ ≫ (g₂ ≫ s₁) = Φ) (e₀' : W₀ = C₁' ≫ (g₁ ≫ s₁')) (e₁' : C₁' ≫ (g₂ ≫ s₁') = Φ) :
    eqToHom e₀ ≫ C₁ ◁ (A ▷ s₁) ≫ eqToHom e₁ = eqToHom e₀' ≫ C₁' ◁ (A ▷ s₁') ≫ eqToHom e₁' := by
  subst hC₁ hs₁; rfl

omit [Bicategory.Strict C] in
/-- Right whiskering transported along an equation of the 1-cell. -/
theorem stbs_wr_congr {a b c : C} {h h' : a ⟶ b} (η : h ⟶ h') {f f' : b ⟶ c} (e : f = f') :
    η ▷ f = eqToHom (by rw [e]) ≫ η ▷ f' ≫ eqToHom (by rw [e]) := by subst e; simp

omit [Bicategory.Strict C] in
/-- Left whiskering transported along an equation of the 1-cell. -/
theorem stbs_wl_congr {a b c : C} {f f' : a ⟶ b} (e : f = f') {h h' : b ⟶ c} (η : h ⟶ h') :
    f ◁ η = eqToHom (by rw [e]) ≫ f' ◁ η ≫ eqToHom (by rw [e]) := by subst e; simp

/-- A left-whiskering context re-associated to the right (`simp` cannot rewrite the 1-cell in the dependent position). -/
theorem stbs_wl_ctx_assoc {a b c d e : C} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) {h h' : d ⟶ e} (η : h ⟶ h') :
    ((f ≫ g) ≫ k) ◁ η =
      eqToHom (by simp only [Category.assoc]) ≫ (f ≫ (g ≫ k)) ◁ η ≫ eqToHom (by simp only [Category.assoc]) :=
  stbs_wl_congr (Category.assoc f g k) η

/-- A right-whiskering suffix re-associated to the right. -/
theorem stbs_wr_ctx_assoc {a b c d e : C} {h h' : a ⟶ b} (η : h ⟶ h') (f : b ⟶ c) (g : c ⟶ d) (k : d ⟶ e) :
    η ▷ ((f ≫ g) ≫ k) =
      eqToHom (by simp only [Category.assoc]) ≫ η ▷ (f ≫ (g ≫ k)) ≫ eqToHom (by simp only [Category.assoc]) :=
  stbs_wr_congr η (Category.assoc f g k)

/-- **The generic lower assembly (ii).** Under the common prefix `p₁ ⊙ p₂ ⊙ p₃ ⊙ p₄` (the unit letters, the coevaluations
and the boxes of `Φ_3^{[2]}`), the left side's lower chain — the swap's E-level cell `A3` (after the letter `ifr`, the
closing-strand letter, and the shift `P'`), the closing's `A8` and `A9` under the shift `Pr` — equals the right side's
lower chain — the mirrored closing `B5` under the braid-shift word `Y` and the intrinsic swap's E-level cell `B8` under
`cST'` — given: `hC`, the two first cells are the compound cell `K` up to casts; `hN`, the closing crosses `K` by the
naturality of the braiding (`K'` the compound cell at its target); `hD`, `K'` is `B8` under the rebracketing letter `ir`
up to casts; and the 1-cell facts `hbl` (the unit braid), `hctx` (the braid-shift word is the shift followed by the
braid, Θ at the compound block), `hcST`, `hli`. -/
theorem stbs_lowerA_core {a x₀₁ x₀₂ x₀₃ x₀ x₁ x₂ y y' j z v v' w₆ w₆' j₃ j₃' : C}
    {p₁ : a ⟶ x₀₁} {p₂ : x₀₁ ⟶ x₀₂} {p₃ : x₀₂ ⟶ x₀₃} {p₄ : x₀₃ ⟶ x₀}
    {ia : x₀ ⟶ x₁} {ifr : x₁ ⟶ x₂} {P' : x₂ ⟶ y} {b' : y ⟶ y'} {ERS : y' ⟶ j} {ESR : y ⟶ j} {bJ : j ⟶ j} {l : j ⟶ z}
    (A3 : b' ≫ ERS ⟶ ESR ≫ bJ)
    {Pr : x₁ ⟶ v} {vf : v ⟶ y} {eSv eSV : v ⟶ j} (A8 : vf ≫ ESR ⟶ eSv) (A9 : eSv ⟶ eSV)
    {b'' : v ⟶ v'} {vEs VEs : v' ⟶ j} (K : b'' ≫ vEs ⟶ eSv ≫ bJ) (K' : b'' ≫ VEs ⟶ eSV ≫ bJ) (B5 : vEs ⟶ VEs)
    {Y : x₀ ⟶ v'} {cST' : x₀ ⟶ w₆} {ir : v ⟶ w₆}
    {brE : w₆ ⟶ w₆'} {EEs : w₆' ⟶ j₃'} {eSE : w₆ ⟶ j₃} {brI : j₃ ⟶ j₃'} (B8 : brE ≫ EEs ⟶ eSE ≫ brI)
    {asI : j₃' ⟶ j₃} {il : j₃ ⟶ j} {li : j₃' ⟶ j}
    {c₁ : (ifr ≫ P') ≫ ((ESR ≫ bJ) ≫ l) = Pr ≫ ((vf ≫ ESR) ≫ l)}
    (hC : CastConj ((ifr ≫ P') ◁ (A3 ▷ l) ≫ eqToHom c₁ ≫ Pr ◁ (A8 ▷ l)) (Pr ◁ (K ▷ l)))
    (hN : b'' ◁ B5 ≫ K' = K ≫ A9 ▷ bJ)
    (hD : CastConj (ir ◁ (B8 ▷ li)) K')
    (hbl : bJ ≫ l = l) (hctx : Y = ia ≫ (Pr ≫ b'')) (hcST : cST' = ia ≫ (Pr ≫ ir)) (hli : li = asI ≫ il)
    {Φ : a ⟶ z}
    {k₁ : (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ (ifr ≫ P')))))) ≫ ((ESR ≫ bJ) ≫ l) =
      (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ Pr))))) ≫ ((vf ≫ ESR) ≫ l)}
    {k₂ : (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ Pr))))) ≫ (eSV ≫ l) = Φ}
    {j' : (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ (ifr ≫ P')))))) ≫ ((b' ≫ ERS) ≫ l) = (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ Y)))) ≫ (vEs ≫ l)}
    {k₃ : (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ Y)))) ≫ (VEs ≫ l) = (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ cST')))) ≫ (((brE ≫ EEs) ≫ asI) ≫ (il ≫ l))}
    {k₄ : (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ cST')))) ≫ (((eSE ≫ brI) ≫ asI) ≫ (il ≫ l)) = Φ} :
    (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ (ifr ≫ P')))))) ◁ (A3 ▷ l) ≫ eqToHom k₁ ≫
        (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ Pr))))) ◁ (A8 ▷ l) ≫ (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ (ia ≫ Pr))))) ◁ (A9 ▷ l) ≫
        eqToHom k₂ =
      eqToHom j' ≫ (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ Y)))) ◁ (B5 ▷ l) ≫ eqToHom k₃ ≫
        (p₁ ≫ (p₂ ≫ (p₃ ≫ (p₄ ≫ cST')))) ◁ ((B8 ▷ asI) ▷ (il ≫ l)) ≫ eqToHom k₄ := by
  subst hcST hli hctx
  obtain ⟨p, q, hD⟩ := hD
  obtain ⟨c₂, c₃, hC⟩ := hC
  have h₁ := congrArg (fun θ => p₁ ◁ (p₂ ◁ (p₃ ◁ (p₄ ◁ (ia ◁ θ))))) hC
  have h₂ := congrArg (fun θ => p₁ ◁ (p₂ ◁ (p₃ ◁ (p₄ ◁ (ia ◁ (Pr ◁ (θ ▷ l))))))) hN
  have h₃ := congrArg (fun θ => p₁ ◁ (p₂ ◁ (p₃ ◁ (p₄ ◁ (ia ◁ (Pr ◁ (θ ▷ l))))))) hD
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom, comp_whiskerRight, eqToHom_whiskerRight, stbs_nest, whisker_assoc,
    stbs_wr_assoc, stbs_wr_congr A9 hbl, stbs_wr_ctx_assoc, Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h₁ h₂ h₃ ⊢
  -- orient the three facts as rewrite rules on the left side's atoms, without casts at their ends
  rw [eq_comm, eqToHom_comp_iff] at h₁
  simp only [← Category.assoc] at h₁
  rw [comp_eqToHom_iff] at h₁
  simp only [Category.assoc, eqToHom_trans] at h₁
  rw [eqToHom_comp_iff] at h₂
  simp only [eqToHom_trans_assoc] at h₂
  rw [eq_comm, eqToHom_comp_iff] at h₂
  simp only [← Category.assoc] at h₂
  rw [comp_eqToHom_iff] at h₂
  simp only [Category.assoc, eqToHom_trans] at h₂
  rw [eqToHom_comp_iff] at h₃
  simp only [← Category.assoc] at h₃
  rw [comp_eqToHom_iff] at h₃
  simp only [Category.assoc, eqToHom_trans] at h₃
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end Generic

section Monoidal
variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]
open MonoidalBicategory

/-- `blockInterchange (u ≫ v) G` inverted, componentwise (the inverse of `blockInterchange_comp_left_hom`). -/
theorem stbs_blockInterchange_comp_left_inv {X X' X'' Y Y' : B} (u : X ⟶ X') (v : X' ⟶ X'') (G : Y ⟶ Y') :
    (blockInterchange (u ≫ v) G).inv =
      (tensorRightComp u v Y).inv ▷ (𝟙 X'' ⊗ₘ G) ≫ (α_ (u ⊗ₘ 𝟙 Y) (v ⊗ₘ 𝟙 Y) (𝟙 X'' ⊗ₘ G)).hom ≫
        (u ⊗ₘ 𝟙 Y) ◁ (blockInterchange v G).inv ≫ (α_ (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ G) (v ⊗ₘ 𝟙 Y')).inv ≫
        (blockInterchange u G).inv ▷ (v ⊗ₘ 𝟙 Y') ≫ (α_ (𝟙 X ⊗ₘ G) (u ⊗ₘ 𝟙 Y') (v ⊗ₘ 𝟙 Y')).hom ≫
        (𝟙 X ⊗ₘ G) ◁ (tensorRightComp u v Y').hom := by
  have h : blockInterchange (u ≫ v) G =
      whiskerLeftIso (𝟙 X ⊗ₘ G) (tensorRightComp u v Y').symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (blockInterchange u G) (v ⊗ₘ 𝟙 Y') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (u ⊗ₘ 𝟙 Y) (blockInterchange v G) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (tensorRightComp u v Y) (𝟙 X'' ⊗ₘ G) :=
    Iso.ext (by simpa using blockInterchange_comp_left_hom u v G)
  rw [h]; simp

end Monoidal

section Braided
variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory BraidedMonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- The braid slide (F') with a suffix: `b ◁ (Σ_{g,f} ▷ k) = cast ≫ Σ_{f,g}⁻¹ ▷ (b' ≫ k) ≫ cast`. -/
theorem stbs_braid_whiskerLeft_interchanger_whiskerRight {X X' Y Y' Z : B} (f : X ⟶ X') (g : Y ⟶ Y') (k : Y' ⊗ X' ⟶ Z) :
    braid X Y ◁ ((interchanger g f).hom ▷ k) =
      eqToHom (by simp only [Category.assoc, reassoc_of% (braid_comp_interchanger_target f g)]) ≫
        (interchanger f g).inv ▷ (braid X' Y' ≫ k) ≫
        eqToHom (by simp only [Category.assoc, reassoc_of% (interchanger_source_comp_braid f g)]) := by
  rw [show braid X Y ◁ ((interchanger g f).hom ▷ k) =
      eqToHom (Category.assoc _ _ _).symm ≫ (braid X Y ◁ (interchanger g f).hom) ▷ k ≫ eqToHom (Category.assoc _ _ _) from by
        simp only [whisker_assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, Category.comp_id, eqToHom_trans, Category.assoc],
    braid_whiskerLeft_interchanger]
  simp only [comp_whiskerRight, eqToHom_whiskerRight, whiskerRight_comp, Bicategory.Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Σ at the cast letter `a• ⊗ U` is a cast. -/
theorem stbs_isCast_blockInterchange_assocInv_tensorId_fst (X Y Z W : B) {U U' : B} (g : U ⟶ U') :
    IsCastIso (blockInterchange (assocInv X Y Z ⊗ₘ 𝟙 W) g) := by
  rw [assocInv_eqToHom, eqToHom_tensorHom_id]; exact isCast_blockInterchange_eqToHom_fst _ g

/-- Σ with the cast letter `a• ⊗ U` on the right is a cast. -/
theorem stbs_isCast_blockInterchange_assocInv_tensorId_snd {U U' : B} (f : U ⟶ U') (X Y Z W : B) :
    IsCastIso (blockInterchange f (assocInv X Y Z ⊗ₘ 𝟙 W)) := by
  rw [assocInv_eqToHom, eqToHom_tensorHom_id]; exact isCast_blockInterchange_eqToHom_snd f _

end Braided

namespace ShadowDatum

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
open MonoidalBicategory BraidedMonoidalBicategory
attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid
variable {R S P : B} (dR : ShadowDatum .lower R) (dS : ShadowDatum .lower S) (dP : ShadowDatum .lower P)

/-- The rebracketing letter of `closeOpen dR dP`. -/
abbrev stbs_rebr : dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P) ⟶ (dR.dual ⊗ R) ⊗ (dP.dual ⊗ P) :=
  assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫ assoc (dR.dual ⊗ R) dP.dual P

/-- **The split (S6 for `T^{bot}_1`).** The pseudonaturality cell of the braiding at `E'_S` and the target of
`closeOpen dR dP` is the cell at `(E'_S, E'_R ⊗ E'_P)` under `U ⊗ rebr`, whiskered by `L_I ⊗ U`, between casts: GM2 four
times (`stbs_blockInterchange_comp_left_inv`), the interchangers at the cast letters are casts. -/
theorem stbs_lowA_split :
    CastConj ((𝟙 (dS.dual ⊗ S) ⊗ₘ stbs_rebr dR dP) ◁
        ((braidNat dS.ev (dR.ev ⊗ₘ dP.ev)).inv ▷ (lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B))))
      (braidNat dS.ev (assocInv dR.dual (R ⊗ dP.dual) P ≫ (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ≫
        assoc (dR.dual ⊗ R) dP.dual P ≫ (dR.ev ⊗ₘ dP.ev) ≫ lunit (unitObj B))).inv := by
  have hr : stbs_rebr dR dP = eqToHom (by simp only [tensorObj_assoc]) := by
    simp only [stbs_rebr, assocInv_eqToHom, assoc_eqToHom, eqToHom_tensorHom_id, eqToHom_trans]
  have hbr := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := dS.dual ⊗ S) (stbs_rebr dR dP)
  have hbr' : braid (dS.dual ⊗ S) (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P)) ≫
      ((assocInv dR.dual (R ⊗ dP.dual) P ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫
        (((assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 (dS.dual ⊗ S)) ≫ (assoc (dR.dual ⊗ R) dP.dual P ⊗ₘ 𝟙 (dS.dual ⊗ S)))) =
      (𝟙 (dS.dual ⊗ S) ⊗ₘ stbs_rebr dR dP) ≫ braid (dS.dual ⊗ S) ((dR.dual ⊗ R) ⊗ (dP.dual ⊗ P)) := by
    rw [hbr, stbs_rebr, comp_tensorHom_id, comp_tensorHom_id]
  have hL := (isCast_blockInterchange_lunit_fst (unitObj B) dS.ev).choose
  have hrS : (𝟙 (dS.dual ⊗ S) ⊗ₘ stbs_rebr dR dP) ≫ (dS.ev ⊗ₘ 𝟙 _) = (dS.ev ⊗ₘ 𝟙 _) ≫ (𝟙 (unitObj B) ⊗ₘ stbs_rebr dR dP) := by
    rw [hr]; exact (isCast_blockInterchange_eqToHom_snd dS.ev _).choose
  have hbL := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := unitObj B) (lunit (unitObj B))
  rw [stbs_braidNat_inv_eq, stbs_braidNat_inv_eq, stbs_blockInterchange_comp_left_inv, stbs_blockInterchange_comp_left_inv,
    stbs_blockInterchange_comp_left_inv, stbs_blockInterchange_comp_left_inv]
  simp only [(isCast_blockInterchange_assocInv_fst _ _ _ _).inv.eq_eqToHom, (isCast_blockInterchange_assoc_fst _ _ _ _).inv.eq_eqToHom,
    (stbs_isCast_blockInterchange_assocInv_tensorId_fst _ _ _ _ _).inv.eq_eqToHom, (isCast_blockInterchange_lunit_fst _ _).inv.eq_eqToHom,
    (isCast_tensorRightComp _ _ _).eq_eqToHom, (isCast_tensorRightComp _ _ _).inv.eq_eqToHom,
    Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, stbs_nest,
    whisker_assoc, ShadowSide.pair]
  refine ⟨?_, ?_, ?_⟩
  · rw [tensorHom_eq_comp (assocInv dR.dual (R ⊗ dP.dual) P ≫ _) dS.ev, comp_tensorHom_id (assocInv dR.dual (R ⊗ dP.dual) P),
      comp_tensorHom_id (assocInv dR.dual R dP.dual ⊗ₘ 𝟙 P), comp_tensorHom_id (assoc (dR.dual ⊗ R) dP.dual P),
      comp_tensorHom_id (dR.ev ⊗ₘ dP.ev), tensorHom_eq_comp (dR.ev ⊗ₘ dP.ev) dS.ev]
    simp only [Category.assoc, reassoc_of% hbr', hL, ShadowSide.pair]
  · have e₁ := (isCast_blockInterchange_assocInv_snd dS.ev dR.dual (R ⊗ dP.dual) P).choose
    have e₂ := (stbs_isCast_blockInterchange_assocInv_tensorId_snd dS.ev dR.dual R dP.dual P).choose
    have e₃ := (isCast_blockInterchange_assoc_snd dS.ev (dR.dual ⊗ R) dP.dual P).choose
    rw [tensorHom_eq_comp dS.ev (assocInv dR.dual (R ⊗ dP.dual) P ≫ _), tensorHom_eq_comp dS.ev (dR.ev ⊗ₘ dP.ev)]
    simp only [id_tensorHom_comp, stbs_rebr, Category.assoc, hbL, reassoc_of% e₁, reassoc_of% e₂,
      reassoc_of% e₃, ShadowSide.pair]
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact stbs_one _ hbr' rfl _ _ _ _

/-- **The join (S2 for the swap's (s4)).** The swap's cell at `(E'_S, E'_R)` followed by `ω^{top}`'s `tensorIdCompLeft` at
`(E'_S, U_{R'} ⊗ f')` (after the strand shift) is the pseudonaturality cell of the braiding at `E'_S` and the compound
letter `(U_{R'} ⊗ f') ⊙ E'_R`, between casts: GM2 (`stbs_blockInterchange_comp_left_inv`) and the braid slide (F') of the
interchanger of `E'_S` with `U ⊗ f'`. -/
theorem stbs_lowA_join
    (k₁ : ((𝟙 (S ⊗ dR.dual) ⊗ₘ (dP.blockClose R ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual) ≫
        (((dS.ev ⊗ₘ dR.ev) ≫ braid (unitObj B) (unitObj B)) ≫ lunit (unitObj B)) =
      cyclicShift S dS.dual ((R ⊗ dP.dual) ⊗ P) dR.dual ≫
        (((𝟙 (dS.dual ⊗ S) ⊗ₘ (𝟙 dR.dual ⊗ₘ dP.blockClose R)) ≫ (dS.ev ⊗ₘ dR.ev)) ≫ lunit (unitObj B))) :
    CastConj
      (((𝟙 (S ⊗ dR.dual) ⊗ₘ (dP.blockClose R ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual) ◁
          ((braidNat dS.ev dR.ev).inv ▷ lunit (unitObj B)) ≫ eqToHom k₁ ≫
        cyclicShift S dS.dual ((R ⊗ dP.dual) ⊗ P) dR.dual ◁
          ((tensorIdCompLeft dS.ev (𝟙 dR.dual ⊗ₘ dP.blockClose R) dR.ev).hom ▷ lunit (unitObj B)))
      (cyclicShift S dS.dual ((R ⊗ dP.dual) ⊗ P) dR.dual ◁
        ((braidNat dS.ev ((𝟙 dR.dual ⊗ₘ dP.blockClose R) ≫ dR.ev)).inv ▷ lunit (unitObj B))) := by
  have hss := (isCast_strandShiftSecond S dS.dual R dR.dual ((R ⊗ dP.dual) ⊗ P) (dP.blockClose R)).choose
  have hbu := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := dS.dual ⊗ S) (𝟙 dR.dual ⊗ₘ dP.blockClose R)
  have hbe := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := unitObj B) dR.ev
  have hbl := (isCast_braidUnitLunitIso (B := B)).choose
  rw [stbs_braidNat_inv_eq, stbs_braidNat_inv_eq, tensorIdCompLeft_hom_eq, stbs_blockInterchange_comp_left_inv,
    blockInterchange_eq_interchanger_symm (𝟙 dR.dual ⊗ₘ dP.blockClose R) dS.ev, Iso.symm_inv]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [stbs_braid_whiskerLeft_interchanger_whiskerRight]
  simp only [← blockInterchange_hom_eq_interchanger_inv, (isCast_tensorRightComp _ _ _).eq_eqToHom,
    (isCast_tensorRightComp _ _ _).inv.eq_eqToHom, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_comp, comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, stbs_nest, whisker_assoc, stbs_wr_assoc, ShadowSide.pair]
  simp only [ShadowSide.pair] at hss hbu hbe
  have htr := (isCast_tensorIdCompRight dS.ev (𝟙 dR.dual ⊗ₘ dP.blockClose R) dR.ev).choose
  refine ⟨?_, ?_, ?_⟩
  · simp only [Category.assoc, hss, reassoc_of% hbu, reassoc_of% htr]
  · simp only [Category.assoc, hbl]
  · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    exact stbs_two _ _ (by rw [hss]; simp only [Category.assoc, hbu]) rfl (by rw [← hbe]; simp only [Category.assoc, hbl]) _ _ _ _ _ _

variable (M : R ⟶ S) (N : S ⟶ P) (Q : P ⟶ R)

/-- The unit braid absorbed by `L_I` (G2's `braidUnitLunitIso`). -/
theorem stbs_bl : braid (unitObj B) (unitObj B) ≫ lunit (unitObj B) = lunit (unitObj B) :=
  (isCast_braidUnitLunitIso (B := B)).choose

/-- Θ at the compound block: the braid-shift word of `ω^{bot}_1 ; T^{bot}_1` after the boxes (the three-block braid, `a`, the
cast letter `E` and the first-block shift) is `U ⊗ a•` followed by `ω^{top}_2`'s shift `P^{(R')}` and the braid
`b_{S'⊗S, R'⊗((R⊗P')⊗P)}`. -/
theorem stbs_lowA_ctx :
    braid (S ⊗ dR.dual) ((R ⊗ dP.dual) ⊗ (P ⊗ dS.dual)) ≫
        (assoc (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫
          ((assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual) ≫ (assocInv (R ⊗ dP.dual) P dS.dual ⊗ₘ 𝟙 (S ⊗ dR.dual))) ≫
            cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual)) =
      (𝟙 (S ⊗ dR.dual) ⊗ₘ assocInv (R ⊗ dP.dual) P dS.dual) ≫
        (cyclicShift S dS.dual ((R ⊗ dP.dual) ⊗ P) dR.dual ≫
          braid (dS.dual ⊗ S) (dR.dual ⊗ ((R ⊗ dP.dual) ⊗ P))) := by
  have hb := BraidedMonoidalBicategoryHexStruct.braid_natural_id_fst (X := S ⊗ dR.dual) (assocInv (R ⊗ dP.dual) P dS.dual)
  have hΘ := (isCast_cyclicShiftBraid ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual).choose
  generalize cyclicShift ((R ⊗ dP.dual) ⊗ P) dR.dual S dS.dual = Pb at hΘ ⊢
  generalize cyclicShift S dS.dual ((R ⊗ dP.dual) ⊗ P) dR.dual = Pr at hΘ ⊢
  simp only [Category.assoc, reassoc_of% (assoc_comp_assocInv (R ⊗ dP.dual) (P ⊗ dS.dual) (S ⊗ dR.dual))]
  rw [← reassoc_of% hb, hΘ]

/-- `L_I ⊗ U_I = a_{I,I,I} ⊙ (U_I ⊗ L_I)` (all casts). -/
theorem stbs_li :
    lunit (unitObj B) ⊗ₘ 𝟙 (unitObj B) = assoc (unitObj B) (unitObj B) (unitObj B) ≫ (𝟙 (unitObj B) ⊗ₘ lunit (unitObj B)) := by
  simp only [lunit_eqToHom, assoc_eqToHom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, eqToHom_trans]

/-- The cast between the swap's (s4) and `ω^{top}_2`'s `tensorIdCompLeft` (the strand shift of `f'` and the unit braid). -/
theorem stbs_lowA_k₁ :
    ((𝟙 (S ⊗ dR.dual) ⊗ₘ (dP.blockClose R ⊗ₘ 𝟙 dS.dual)) ≫ cyclicShift S dS.dual R dR.dual) ≫
        (((dS.ev ⊗ₘ dR.ev) ≫ braid (unitObj B) (unitObj B)) ≫ lunit (unitObj B)) =
      cyclicShift S dS.dual ((R ⊗ dP.dual) ⊗ P) dR.dual ≫
        (((𝟙 (dS.dual ⊗ S) ⊗ₘ (𝟙 dR.dual ⊗ₘ dP.blockClose R)) ≫ (dS.ev ⊗ₘ dR.ev)) ≫ lunit (unitObj B)) := by
  have hss := (isCast_strandShiftSecond S dS.dual R dR.dual ((R ⊗ dP.dual) ⊗ P) (dP.blockClose R)).choose
  rw [hss]
  generalize cyclicShift S dS.dual ((R ⊗ dP.dual) ⊗ P) dR.dual = Pr
  simp only [Category.assoc, stbs_bl]

end ShadowDatum

end Cattrace
