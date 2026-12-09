import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlide
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTop
import Cattrace.Bicategory.Monoidal.NecklaceSigma.SinkSlideTopEmpty
import Cattrace.Bicategory.Monoidal.NecklaceSigma.BraidFaces

/-!
# The Σ-commutation library, part 10: a sink slid to the top against its bottom carry (W3 hand, 2026-10-31)

κ v5's normal form slides every sink to the TOP of the word: a bottom sink `F : y₁ ⊗ y₂ ⟶ 𝟙` at the strands `y₁ y₂` passes the strands
`Z₁, …, Zₙ` one by one (`slideOverT`, the crossing letters `slideBlock y₁ y₂ Zᵢ Tᵢ`) and goes over the top of the last one (`slideOverTop`),
where it becomes the top sink `(𝟙 Z ⊗ₘ F) ≫ runit Z`; its swap with a partner `E` on the strands above is then spelled at depth `n`
(`tlComp₂₂ Z₁ (… (tlComp₂₂Top Zₙ (sinkTopEmptyPast F E₀)))` for a sink partner, `topBoxPastSink` for a box). A side's step spells the same
swap at the bottom, `sinkBottomPast F (𝟙 Z₁ ⊗ₘ (… ⊗ₘ E₀'))`. The two are cast-conjugate ("DEPTH ?" heads of the S5/S13/S17 walks): the
faces are the landed cores `slideOverT_core` (one slide), `sinkTopEmptyPast_slide_core` (over the top, sink partner), `slideOverTop_core`
(over the top, box partner); this module turns them into the hom-oriented face `sink_slide_face`, the depth step `sink_slide_step`
(a face chain one strand deeper, the crossing letters merged `slideBlock ≫ (𝟙 Z ⊗ₘ c)`), the top faces (`sinkTopEmptyPast_slide_core` itself for a sink partner, `sink_slide_top_box_face`
for a box partner), and the splice `CastConj.splice_left` into the engine's `(α_).inv ≫ − ▷ rest ≫ (α_).hom`. A head of the family
is `splice_left` of a chain `sink_slide_step … (sink_slide_step … (sinkTopEmptyPast_slide_core …))` under the common prefix
(`sink_slide_step_symm` for the engine's `.symm` carries, `whiskerLeft_eq_W` to respell the merged crossing letters as the word's).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

namespace CastConj

variable {B : Type u} [Bicategory.{w, v} B]

/-- **The splice of a left-whiskered conjugacy.** From `CastConj (c ◁ θ) σ` (the crossings `c` before the deeper swap `θ`, against the swap
`σ` at the bottom), the engine's spellings with the rest `rest` are conjugate: `c ◁ ((α_).inv ≫ θ ▷ rest ≫ (α_).hom)` against
`(α_).inv ≫ σ ▷ rest ≫ (α_).hom` (`whisker_assoc`, the associators casts). -/
theorem splice_left [Bicategory.Strict B] {X Y Y' T m n m' n' : B} {a : X ⟶ m} {b : m ⟶ Y'} {a' : X ⟶ m'} {b' : m' ⟶ Y'}
    {σ : a ≫ b ⟶ a' ≫ b'} {c : X ⟶ Y} {p : Y ⟶ n} {q : n ⟶ Y'} {p' : Y ⟶ n'} {q' : n' ⟶ Y'} {θ : p ≫ q ⟶ p' ≫ q'}
    (rest : Y' ⟶ T) (h : CastConj (c ◁ θ) σ) :
    CastConj (c ◁ ((α_ p q rest).inv ≫ θ ▷ rest ≫ (α_ p' q' rest).hom)) ((α_ a b rest).inv ≫ σ ▷ rest ≫ (α_ a' b' rest).hom) := by
  have e : c ◁ ((α_ p q rest).inv ≫ θ ▷ rest ≫ (α_ p' q' rest).hom) =
      c ◁ (α_ p q rest).inv ≫ ((α_ c (p ≫ q) rest).inv ≫ (c ◁ θ) ▷ rest ≫ (α_ c (p' ≫ q') rest).hom) ≫ c ◁ (α_ p' q' rest).hom := by
    rw [whisker_assoc]; simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
  refine CastConj.symm (CastConj.of_eq ?_ e)
  refine CastConj.comp_left (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _).inv) ?_
  refine CastConj.comp_right ?_ (IsCast.whiskerLeft _ (IsCastIso.associator _ _ _))
  refine CastConj.comp_left (IsCastIso.associator _ _ _).inv ?_
  refine CastConj.comp_right ?_ (IsCastIso.associator _ _ _)
  exact CastConj.symm (CastConj.comp_left (IsCastIso.associator _ _ _).inv
    (CastConj.comp_right (h.whiskerRight rest) (IsCastIso.associator _ _ _)))

/-- The whiskering 1-cell of a conjugacy's `Σ`-side may be respelled by a 1-cell equation (the merged crossing letters against the word's
separate letters). -/
theorem whiskerLeft_eq_W {X Y Z : B} {u u' : Z ⟶ X} (hu : u = u') {s t : X ⟶ Y} {s' t' : Z ⟶ Y} {W : s ⟶ t} {θ : s' ⟶ t'}
    (h : CastConj (u ◁ W) θ) : CastConj (u' ◁ W) θ := by
  subst hu; exact h

/-- Three `whiskerLeft` layers merge into one (`whiskerLeft_whiskerLeft` twice). -/
theorem whiskerLeft_whiskerLeft₃ [Bicategory.Strict B] {Z₀ Z₁ Z₂ X Y : B} (u : Z₀ ⟶ Z₁) (v : Z₁ ⟶ Z₂) (w : Z₂ ⟶ X) {s t : X ⟶ Y}
    (θ : s ⟶ t) : CastConj ((u ≫ v ≫ w) ◁ θ) (u ◁ (v ◁ (w ◁ θ))) :=
  ((CastConj.whiskerLeft_whiskerLeft v w θ).whiskerLeft u).trans (CastConj.whiskerLeft_whiskerLeft u (v ≫ w) θ)

/-- Four `whiskerLeft` layers merge into one. -/
theorem whiskerLeft_whiskerLeft₄ [Bicategory.Strict B] {Z₀ Z₁ Z₂ Z₃ X Y : B} (u : Z₀ ⟶ Z₁) (v : Z₁ ⟶ Z₂) (w : Z₂ ⟶ Z₃) (x : Z₃ ⟶ X)
    {s t : X ⟶ Y} (θ : s ⟶ t) : CastConj ((u ≫ v ≫ w ≫ x) ◁ θ) (u ◁ (v ◁ (w ◁ (x ◁ θ)))) :=
  ((CastConj.whiskerLeft_whiskerLeft₃ v w x θ).whiskerLeft u).trans (CastConj.whiskerLeft_whiskerLeft u (v ≫ w ≫ x) θ)

end CastConj

namespace MonoidalBicategory

open BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-- **One slide, hom orientation** (`slideOverT_core` read backwards): the bottom carry of the sink `F` past `𝟙 Z ⊗ₘ E` is conjugate to the
slide block over `Z` followed by the carry one strand deeper. -/
theorem sink_slide_face {y₁ y₂ T T' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) (E : T ⟶ T') :
    CastConj (slideBlock y₁ y₂ Z T ◁ (tlComp₂₂ Z (sinkBottomPast F E)).hom) (sinkBottomPast F (𝟙 Z ⊗ₘ E)).hom := by
  have h := CastConj.inv (W := whiskerLeftIso (slideBlock y₁ y₂ Z T) (tlComp₂₂ Z (sinkBottomPast F E).symm))
    (e := (sinkBottomPast F (𝟙 Z ⊗ₘ E)).symm)
    (by simpa only [whiskerLeftIso_hom] using slideOverT_core F Z E)
  simpa only [whiskerLeftIso_inv, Iso.symm_inv, tlComp₂₂_symm_inv] using h

/-- **The depth step.** A face chain `c ◁ θ` at the sink's current depth, conjugate to the bottom carry past `E`, lifts one strand: the
crossing letters merge to `slideBlock y₁ y₂ Z T ≫ (𝟙 Z ⊗ₘ c)` and the swap to `tlComp₂₂ Z θ`, against the bottom carry past `𝟙 Z ⊗ₘ E`. -/
theorem sink_slide_step {y₁ y₂ T T' Q n n' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) {E : T ⟶ T'}
    {c : y₁ ⊗ (y₂ ⊗ T) ⟶ Q} {p : Q ⟶ n} {q : n ⟶ T'} {p' : Q ⟶ n'} {q' : n' ⟶ T'} {θ : p ≫ q ≅ p' ≫ q'}
    (h : CastConj (c ◁ θ.hom) (sinkBottomPast F E).hom) :
    CastConj ((slideBlock y₁ y₂ Z T ≫ (𝟙 Z ⊗ₘ c)) ◁ (tlComp₂₂ Z θ).hom) (sinkBottomPast F (𝟙 Z ⊗ₘ E)).hom := by
  have h₁ := (CastConj.tlComp₂₂_whiskerLeft Z h).whiskerLeft (slideBlock y₁ y₂ Z T)
  exact ((sink_slide_face F Z E).trans h₁).trans (CastConj.whiskerLeft_whiskerLeft _ _ _)

/-- **The depth step, inverse orientation** (`sink_slide_step` for the engine's `.symm` carries): a face chain `c ◁ θ` against the inverse
carry `(sinkBottomPast F E).symm` lifts one strand to `(sinkBottomPast F (𝟙 Z ⊗ₘ E)).symm`. -/
theorem sink_slide_step_symm {y₁ y₂ T T' Q n n' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (Z : B) {E : T ⟶ T'}
    {c : y₁ ⊗ (y₂ ⊗ T) ⟶ Q} {p : Q ⟶ n} {q : n ⟶ T'} {p' : Q ⟶ n'} {q' : n' ⟶ T'} {θ : p ≫ q ≅ p' ≫ q'}
    (h : CastConj (c ◁ θ.hom) (sinkBottomPast F E).symm.hom) :
    CastConj ((slideBlock y₁ y₂ Z T ≫ (𝟙 Z ⊗ₘ c)) ◁ (tlComp₂₂ Z θ).hom) (sinkBottomPast F (𝟙 Z ⊗ₘ E)).symm.hom := by
  have h₁ := (CastConj.tlComp₂₂_whiskerLeft Z h).whiskerLeft (slideBlock y₁ y₂ Z T)
  exact ((slideOverT_core F Z E).trans h₁).trans (CastConj.whiskerLeft_whiskerLeft _ _ _)

/-! The top face with a SINK partner is the landed `sinkTopEmptyPast_slide_core F Z E₀` (NecklaceSigma.SinkSlideTopEmpty), already in the
shape of `sink_slide_step`'s hypothesis: `CastConj (slideBlock y₁ y₂ Z (t₁ ⊗ t₂) ◁ (tlComp₂₂Top Z (sinkTopEmptyPast F E₀)).hom)
(sinkBottomPast F (sinkUnder Z E₀)).hom`; cite it, do not restate it. -/
/-- **The top face, box partner** (`slideOverTop_core` read backwards): the sink goes over the top of `Z` and swaps there with the box
`E : Z ⟶ Z'` on that strand (`topBoxPastSink F E` after the block `topBlock y₁ y₂ Z`), against the bottom carry past `E`. -/
theorem sink_slide_top_box_face {y₁ y₂ Z Z' : B} (F : y₁ ⊗ y₂ ⟶ unitObj B) (E : Z ⟶ Z') :
    CastConj (topBlock y₁ y₂ Z ◁ (topBoxPastSink F E).inv) (sinkBottomPast F E).hom := by
  have h := CastConj.inv (W := whiskerLeftIso (topBlock y₁ y₂ Z) (topBoxPastSink F E)) (e := (sinkBottomPast F E).symm)
    (by simpa only [whiskerLeftIso_hom] using slideOverTop_core F E)
  simpa only [whiskerLeftIso_inv, Iso.symm_inv] using h

end MonoidalBicategory

end Cattrace
