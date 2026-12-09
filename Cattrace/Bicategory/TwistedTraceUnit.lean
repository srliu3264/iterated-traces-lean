import Cattrace.Bicategory.TwistedTrace

/-!
# The twisted trace with respect to the unit 1-cell

Ponto–Shulman, *Shadows and traces in bicategories*, Proposition 7.4 (`thm:tr-unit`,
`literature/ponto-shulman-shadows-traces-bicategories/src/traces_bicat.tex` lines 1871-1877; PDF
`literature/ponto-shulman-shadows-traces-bicategories/0910.1306.pdf` pages 23-24, arXiv v3): "If
`f : Q ⊙ U_R → U_R ⊙ P` is any 2-cell, we have `tr(f) = ⟨f⟩`." Campbell–Ponto cite it as [PS13, 7.4]
in the proof of Lemma 4.11 (`literature/iterated_traces-src/iterated_traces.tex` line 639). DAG node
`ps_bicat_7_4`.

The unit 1-cell `U_R` is its own dual (node `mathlib_identity_adjunction`): `(U_R, U_R)` is a dual
pair with `η_U = r_U⁻¹` and `ε_U = r_U`, Mathlib's `CategoryTheory.Bicategory.Adjunction.id R`. For
`P, Q ∈ B(R, R)` and `f : P ⊙ U_R → U_R ⊙ Q` (the paper's letters, Definition 2.14, which exchange
Ponto–Shulman's `Q` and `P`), the twisted trace `tr_{U_R}(f) : ⟨P⟩ → ⟨Q⟩` with respect to this dual
pair (`Cattrace.ShadowStructure.twistedTrace`) is `⟨r_P⁻¹ ; f ; l_Q⟩`: the shadow functor applied to
`f` with the unit isomorphisms of `B` absorbed, which Ponto–Shulman write `⟨f⟩`.

Notation as in `Cattrace.Bicategory.Shadow`: `M ⊙ N` is `M ≫ N`, `U_R` is `𝟙 R`, `l`, `r` are `λ_`,
`ρ_`, `a` is `α_`; composition is written diagrammatically, `f ; g` = first `f`, then `g`.

## Main results

* `Cattrace.ShadowStructure.twistedTrace_adjunctionId`: `tr_{U_R}(f) = ⟨r_P⁻¹ ; f ; l_Q⟩`.
-/

universe w v u v' u'

open CategoryTheory Bicategory

namespace Cattrace

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T]
  {sh : ∀ R : B, (R ⟶ R) ⥤ T}

namespace ShadowStructure

/-- Ponto–Shulman, Proposition 7.4 (`traces_bicat.tex` lines 1871-1877; cited by Campbell–Ponto as
[PS13, 7.4] at `iterated_traces.tex` line 639; DAG node `ps_bicat_7_4`): for a shadow structure `S`
on the functors `sh`, a 0-cell `R`, 1-cells `P, Q ∈ B(R, R)` and a 2-cell `f : P ⊙ U_R → U_R ⊙ Q`,
the twisted trace of `f` with respect to the unit `U_R`, self-dual by `Bicategory.Adjunction.id R`
(`η_U = r_U⁻¹`, `ε_U = r_U`; node `mathlib_identity_adjunction`), is the shadow of `f` with the unit
isomorphisms absorbed: `tr_{U_R}(f) = ⟨r_P⁻¹ ; f ; l_Q⟩ : ⟨P⟩ → ⟨Q⟩`.

Proof (Ponto–Shulman state it without proof, "so tautologous as to not be worth drawing"; the node's
steps, written `U := U_R`, `⟨−⟩ := sh R`):

1. Unfolding `twistedTrace` with `M = N = U`, `η_U = r_U⁻¹`, `ε_U = r_U`, `tr_U(f)` is the composite
   `⟨P⟩ --⟨r_P⁻¹⟩--> ⟨P ⊙ U⟩ --⟨P ◁ η_U⟩--> ⟨P ⊙ (U ⊙ U)⟩ --⟨a⁻¹⟩--> ⟨(P ⊙ U) ⊙ U⟩
   --⟨f ▷ U⟩--> ⟨(U ⊙ Q) ⊙ U⟩ --θ_{U ⊙ Q, U}--> ⟨U ⊙ (U ⊙ Q)⟩ --⟨a⁻¹⟩--> ⟨(U ⊙ U) ⊙ Q⟩
   --⟨ε_U ▷ Q⟩--> ⟨U ⊙ Q⟩ --⟨l_Q⟩--> ⟨Q⟩`.
2. `(P ◁ r_U⁻¹) ; a⁻¹ = r_{P ⊙ U}⁻¹`, because `r_{P ⊙ U} = a_{P,U,U} ; (P ◁ r_U)`
   (`Bicategory.rightUnitor_comp`).
3. `a⁻¹ ; (r_U ▷ Q) = a⁻¹ ; (l_U ▷ Q) = l_{U ⊙ Q}`, because `l_U = r_U` for the unit 1-cell
   (`Bicategory.unitors_equal`) and `l_{U ⊙ Q} = a⁻¹_{U,U,Q} ; (l_U ▷ Q)`
   (`Bicategory.leftUnitor_comp`).
4. `θ_{U ⊙ Q, U} ; ⟨l_{U ⊙ Q}⟩ = ⟨r_{U ⊙ Q}⟩` by the unit axiom of the shadow, `S.θ_leftUnitor`,
   applied to the 1-cell `U ⊙ Q ∈ B(R, R)`; with step 3, the three arrows after `⟨f ▷ U⟩` compose to
   `⟨r_{U ⊙ Q}⟩`.
5. By naturality of the right unitor in `f : P ⊙ U → U ⊙ Q` (`Bicategory.rightUnitor_naturality`,
   `(f ▷ U) ; r_{U ⊙ Q} = r_{P ⊙ U} ; f`) and functoriality of `⟨−⟩`,
   `⟨r_{P ⊙ U}⁻¹⟩ ; ⟨f ▷ U⟩ ; ⟨r_{U ⊙ Q}⟩ = ⟨f⟩`.
6. Hence `tr_U(f) = ⟨r_P⁻¹⟩ ; ⟨f⟩ ; ⟨l_Q⟩ = ⟨r_P⁻¹ ; f ; l_Q⟩` by functoriality of `⟨−⟩`. -/
theorem twistedTrace_adjunctionId (S : ShadowStructure sh) {R : B} {P Q : R ⟶ R}
    (f : P ≫ 𝟙 R ⟶ 𝟙 R ≫ Q) :
    S.twistedTrace (Bicategory.Adjunction.id R) f = (sh R).map ((ρ_ P).inv ≫ f ≫ (λ_ Q).hom) := by
  have h2 : P ◁ (ρ_ (𝟙 R)).inv ≫ (α_ P (𝟙 R) (𝟙 R)).inv = (ρ_ (P ≫ 𝟙 R)).inv := by
    bicategory_coherence
  have h3 : (α_ (𝟙 R) (𝟙 R) Q).inv ≫ (ρ_ (𝟙 R)).hom ▷ Q = (λ_ (𝟙 R ≫ Q)).hom := by
    bicategory_coherence
  unfold twistedTrace
  dsimp only [Bicategory.Adjunction.id]
  rw [← Functor.map_comp_assoc (sh R) (P ◁ (ρ_ (𝟙 R)).inv) (α_ P (𝟙 R) (𝟙 R)).inv, h2,
    ← Functor.map_comp_assoc (sh R) (α_ (𝟙 R) (𝟙 R) Q).inv ((ρ_ (𝟙 R)).hom ▷ Q), h3,
    S.θ_leftUnitor_assoc,
    ← Functor.map_comp_assoc (sh R) (f ▷ 𝟙 R) (ρ_ (𝟙 R ≫ Q)).hom, rightUnitor_naturality,
    Functor.map_comp_assoc, ← Functor.map_comp_assoc (sh R) (ρ_ (P ≫ 𝟙 R)).inv (ρ_ (P ≫ 𝟙 R)).hom,
    Iso.inv_hom_id, Functor.map_id, Category.id_comp, Functor.map_comp, Functor.map_comp]

end ShadowStructure

end Cattrace
