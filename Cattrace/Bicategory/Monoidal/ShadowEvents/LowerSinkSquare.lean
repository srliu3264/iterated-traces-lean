import Cattrace.Bicategory.Monoidal.ShadowEvents.LowerSinkSigma

/-!
# The sink-slot square of the raw lower rearrangement: its 2-cells; `Γ` natural in the sink slot from the inner-sink square

SHEAF G4 hand CCL, 2026-12-02. For a 2-cell `φ : dR.ev ⟶ e'` of the sink of the first datum: the 2-cells that `φ` induces on the
zigzag 1-cell (`zigSinkMap`), on the source word (`shSinkMapSrc`) and, inside the zigzag box, on the target word (`shSinkMapTgt`) of
the raw rearrangement `Γ_{R,S}(M, N)`. `κ_{R,S}(M, N)` (`kappaLower_natural_sink`) and `σ_{R,S}(M, N)` (`sigmaLower_natural_sink`) are
natural in the sink of `dR`; the third square, of `κ_{S,R}(N, M)⁻¹`, where the sink of `dR` is the INNER sink, is stated here as the
proposition `KappaInvInnerSinkSquare` and proved in `…ShadowEvents.LowerInnerSink` (`kappaInvInnerSinkSquare`);
`gammaLower_natural_sink_of` pastes the three squares (DAG node `lem_shadow_rearrangement_raw_natural_slots`, (a)).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace.ShadowEvents
open MonoidalBicategory BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B] {R S : B}
  (dR : ShadowEvents R) (dS : ShadowEvents S)
  {e' : dR.dual ⊗ R ⟶ unitObj B} (φ : dR.ev ⟶ e') (M : R ⟶ S) (N : S ⟶ R)

/-- `φ` on the zigzag 1-cell `T_R = L•_R ⊙ (C'_R ⊗ U_R) ⊙ a ⊙ (U_R ⊗ E'_R) ⊙ R_R`, at its sink. -/
def zigSinkMap : dR.T ⟶ (dR.withSink e').T :=
  lunitInv R ◁ ((dR.coev ⊗ₘ 𝟙 R) ◁ (assoc R dR.dual R ◁ ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ φ) ▷ runit R)))

/-- `φ` on the source word `sh_R(M ⊙ T_S ⊙ N)`, at its (outer) sink. -/
def shSinkMapSrc : dR.sh (M ≫ (dS.T ≫ N)) ⟶ (dR.withSink e').sh (M ≫ (dS.T ≫ N)) :=
  dR.coev ◁ (((M ≫ (dS.T ≫ N)) ⊗ₘ 𝟙 dR.dual) ◁ (braid R dR.dual ◁ φ))

/-- `φ` on the target word `sh_S(N ⊙ T_R ⊙ M)`, inside the box `T_R`. -/
def shSinkMapTgt : dS.sh (N ≫ (dR.T ≫ M)) ⟶ dS.sh (N ≫ ((dR.withSink e').T ≫ M)) :=
  dS.coev ◁ ((tensorFun B).map₂ ((N ◁ (zigSinkMap dR φ ▷ M)) ×ₘ 𝟙 (𝟙 dS.dual)) ▷ (braid S dS.dual ≫ dS.ev))

/-- **The inner-sink square of `κ⁻¹`** (a proposition; proved in `…ShadowEvents.LowerInnerSink`, `kappaInvInnerSinkSquare`):
`κ_{S,R}(N, M)⁻¹` is natural in the sink of `dR`, which is the inner sink of its zigzag box. -/
def KappaInvInnerSinkSquare : Prop :=
  neckSinkMapSwap dR dS φ M N ≫ (kappaLower dS (dR.withSink e') N M).inv =
    (kappaLower dS dR N M).inv ≫ shSinkMapTgt dR dS φ M N

/-- **`Γ_{R,S}(M, N)` is natural in the sink slot of `dR`, given the square of `κ_{S,R}(N, M)⁻¹`.** -/
theorem gammaLower_natural_sink_of (hK : KappaInvInnerSinkSquare dR dS φ M N) :
    shSinkMapSrc dR dS φ M N ≫ (gammaLower (dR.withSink e') dS M N).hom =
      (gammaLower dR dS M N).hom ≫ shSinkMapTgt dR dS φ M N := by
  have h1 := kappaLower_natural_sink dR dS φ M N
  have h2 := sigmaLower_natural_sink dR dS φ M N
  unfold KappaInvInnerSinkSquare at hK
  simp only [gammaLower, Iso.trans_hom, Iso.symm_hom, shSinkMapSrc, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, hK]

end Cattrace.ShadowEvents
