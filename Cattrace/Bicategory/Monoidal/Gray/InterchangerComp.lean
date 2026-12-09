import Cattrace.Bicategory.Monoidal.Gray
import Cattrace.Bicategory.Monoidal.Gray.InterchangerHom

/-!
# The interchanger of a composite in a Gray monoid (GM2)

DAG node `lem_gray_interchanger_comp`, in its own module (one module per node); the theorems were stated
(stage 2, G2, 2026-10-25) in the namespace `Cattrace.MonoidalBicategory` with the names of the node's
`lean.declarations`, and are proved here (stage 3, G1, 2026-10-25) with the statements unchanged. Source: Pstrągowski, *On dualizable objects
in monoidal bicategories*, `literature/pstragowski-dualizable-objects/src/on_dualizable_objects_in_monoidal_bicategories.tex`,
Conventions, lines 207-209 ('first the maps on the left', which identifies f_1 ⊗ ... ⊗ f_n through these pastings); the derivation from the pseudofunctor axioms of `⊗` and the fields of
`Cattrace.IsGrayMonoid` is the node's (agent-written, `proof_source.by = agent`).

## Statement

Setting: B is a Gray monoid (def_gray_monoid: a monoidal bicategory def_monoidal_bicategory whose
underlying bicategory is a 2-category, with ⊗ cubical and a, L, R, π, λ, μ, ρ identities; in Lean
[MonoidalBicategory B] [IsGrayMonoid B]). Composition is diagrammatic (f ⊙ g = 'f then g', Mathlib f
≫ g); X ⊗ k := U_X ⊗ k and f ⊗ Y := f ⊗ U_Y; χ_{(f,g),(f',g')} : (f ⊙ f') ⊗ (g ⊙ g') ≅ (f ⊗ g) ⊙ (f'
⊗ g') is the tensorator (Mathlib ⊗.mapComp). The interchanger Σ_{f,k} : (f ⊗ Y) ⊙ (X' ⊗ k) ≅ (X ⊗ k)
⊙ (f ⊗ Y') (Pstrągowski line 208, his Σ_{f,g} : (1 ⊗ g)(f ⊗ 1) ⇒ (f ⊗ 1)(1 ⊗ g) in function order)
is, in any monoidal bicategory, the composite χ⁻¹_{(f,U_Y),(U_{X'},k)} ; ⊗(r_f ; l_f⁻¹, l_k ; r_k⁻¹)
; χ_{(U_X,k),(f,U_{Y'})} (Lean: Cattrace.MonoidalBicategory.interchanger f k). Claim (GM2): the
interchanger of a composite is the pasting of two interchangers. (i) For f : X → X', f' : X' → X'',
k : Y → Y': Σ_{f ⊙ f',k} = [the cubical identification ((f ⊙ f') ⊗ Y) ⊙ (X'' ⊗ k) = ((f ⊗ Y) ⊙ (f' ⊗
Y)) ⊙ (X'' ⊗ k)] ; a° ; ((f ⊗ Y) ◁ Σ_{f',k}) ; a°⁻¹ ; (Σ_{f,k} ▷ (f' ⊗ Y')) ; a° ; [the cubical
identification (X ⊗ k) ⊙ ((f ⊗ Y') ⊙ (f' ⊗ Y')) = (X ⊗ k) ⊙ ((f ⊙ f') ⊗ Y')], where a° are the
associators of B (identities up to cast, B being a 2-category) and the cubical identifications are
the equations (f ⊙ f') ⊗ U_Y = (f ⊗ U_Y) ⊙ (f' ⊗ U_Y) of def_gray_monoid. (ii) Mirror: for f : X →
X', k : Y → Y', k' : Y' → Y'', Σ_{f,k ⊙ k'} = [X' ⊗ (k ⊙ k') = (X' ⊗ k) ⊙ (X' ⊗ k')] ; a°⁻¹ ;
(Σ_{f,k} ▷ (X' ⊗ k')) ; a° ; ((X ⊗ k) ◁ Σ_{f,k'}) ; a°⁻¹ ; [(X ⊗ k) ⊙ (X ⊗ k') = X ⊗ (k ⊙ k')].

## Proof as formalized (stage 3)

The route is shorter than the node's five steps and uses no unitor naturality: since `B` is a 2-category,
`B × B` is one too (Mathlib's `Strict (B × C)` instance), so the middle 2-cell of `interchanger f g`, `⊗` of
the unitor pair, is `⊗.map₂` of a *cast* in `B × B` (`interchanger_hom_eq`: `Σ_{f,g} = χ⁻¹ ; ⊗(eqToHom) ; χ`,
in any monoidal bicategory whose underlying bicategory is strict; module `Gray.InterchangerHom`, node
`lem_gray_interchanger_hom_eqToHom`). Both claims are then instances of one
lemma about a pseudofunctor `T` between 2-categories (`Cattrace.Pseudofunctor.mapComp_pasting_left`, and its
mirror `mapComp_pasting_right`): for 1-cells `a, b, c` and `b', c'`, `a', b''` with `b ⊙ c = b' ⊙ c'`,
`a ⊙ b' = a' ⊙ b''`, and `χ_{a,b}`, `χ_{b'',c'}` casts (the cubical hypotheses), the composite
`χ⁻¹_{a⊙b,c} ; T(cast) ; χ_{a',b''⊙c'}` equals the pasting
`cast ⊗≫ T a ◁ (χ⁻¹_{b,c} ; T(cast) ; χ_{b',c'}) ⊗≫ (χ⁻¹_{a,b'} ; T(cast) ; χ_{a',b''}) ▷ T c' ⊗≫ cast`.
Its proof: the composite 1-cells `a ⊙ b`, `b'' ⊙ c'` are taken as variables with equations and
substituted; the middle cast of `B × B` factors as `α ; a ◁ cast ; α⁻¹ ; cast ▷ c' ; α` (all casts in a
2-category, `simp`); `T.map₂` of that composite is rewritten by the pseudofunctor axioms
`map₂_associator` (triples `(a, b, c)` and `(a', b'', c')`), `map₂_associator_inv` (triple `(a, b', c')`),
`map₂_whisker_left`, `map₂_whisker_right`; the five `χ⁻¹ ; χ` pairs cancel, and `simp` with
`Strict.associator_eqToIso`, the cubical casts and `eqToHom_trans` brings both sides to the same normal
form. The instance for (i) is `T = ⊗`, `a = (f, U_Y)`, `b = (f', U_Y)`, `c = (U_{X''}, k)`,
`b' = (U_{X'}, k)`, `c' = (f', U_{Y'})`, `a' = (U_X, k)`, `b'' = (f, U_{Y'})`, with the cubical casts
`IsGrayMonoid.tensor_mapComp_id_right`; (ii) is the mirror with `tensor_mapComp_id_left`.

## Proof (the node's steps, as planned in stage 2)

1. Unfold both sides of (i). By cubicality (def_gray_monoid: ⊗(U_Z, U_Z) = U and
   χ_{(f,U_Y),(f',U_Y)} a cast), (f ⊙ f') ⊗ U_Y = (f ⊗ U_Y) ⊙ (f' ⊗ U_Y) and the tensorator at the
   pair ((f, U_Y), (f', U_Y)) is the identity up to cast; the same for the pairs ((f, U_{Y'}), (f',
   U_{Y'})) and ((U_X, k), (U_X, U_Y')) occurring below. [uses: def_gray_monoid]
2. The associativity axiom map₂_associator of the pseudofunctor ⊗ at the triple (f, U_Y), (f', U_Y),
   (U_{X''}, k) expresses ⊗ of the associator of B × B through χ_{((f,U)⊙(f',U)),(U,k)},
   χ_{(f,U),(f',U)} ▷ ⊗(U,k), the associator of B and ⊗(f,U) ◁ χ_{(f',U),(U,k)},
   χ_{(f,U),((f',U)⊙(U,k))}; with the cast tensorators of step 1 and the associators of the
   2-category B casts (def_gray_monoid: strict), this rewrites χ⁻¹_{(f⊙f',U_Y),(U_{X''},k)} as a° ;
   ((f ⊗ Y) ◁ χ⁻¹_{(f',U_Y),(U_{X''},k)}) up to cast. [uses: mathlib_pseudofunctor, def_gray_monoid,
   mathlib_bicategory]
3. Likewise map₂_associator at the triples (f, U_Y), (U_{X'}, k), (f', U_{Y'}) and (U_X, k), (f,
   U_{Y'}), (f', U_{Y'}) rewrites the middle tensorator χ_{(f,U_Y),(U_{X'},k)} ▷ (f' ⊗ Y') and the
   last χ_{(U_X,k),(f⊙f',U_{Y'})} as the corresponding pastings of the tensorators of Σ_{f,k} and
   Σ_{f',k}. [uses: mathlib_pseudofunctor, mathlib_bicategory]
4. The middle 2-cell ⊗(r_{f⊙f'} ; l_{f⊙f'}⁻¹, l_k ; r_k⁻¹) splits, by map₂_comp and the coherence of
   the unitors and associators of B (identities in a 2-category), into ⊗(r_{f'} ; l⁻¹, l_k ; r_k⁻¹)
   whiskered by f ⊗ Y followed by ⊗(r_f ; l⁻¹, l_k ; r_k⁻¹) whiskered by f' ⊗ Y', with the cast
   tensorators of step 1 in between. [uses: mathlib_pseudofunctor, mathlib_bicategory,
   def_gray_monoid]
5. Assembling steps 2-4 gives exactly the pasting on the right of (i), the associators a° of B being
   casts. (ii) is the mirror, with the triples (f, U_Y), (U_{X'}, k), (U_{X'}, k') etc. and the
   cubical equation U_Z ⊗ (k ⊙ k') = (U_Z ⊗ k) ⊙ (U_Z ⊗ k'). [uses: def_gray_monoid,
   mathlib_bicategory]
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace.Pseudofunctor

variable {J : Type u₁} [Bicategory.{w₁, v₁} J] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  [Bicategory.Strict J] [Bicategory.Strict C] (T : J ⥤ᵖ C)

/-- Pasting lemma for the composition constraints of a pseudofunctor `T` between 2-categories (the
engine of GM2 (i)). Given 1-cells `a : x ⟶ y`, `b : y ⟶ z`, `c : z ⟶ w` and `b' : y ⟶ y'`, `c' : y' ⟶ w`,
`a' : x ⟶ x'`, `b'' : x' ⟶ y'` with `b ≫ c = b' ≫ c'` and `a ≫ b' = a' ≫ b''`, and with the constraints
`χ_{a,b}` and `χ_{b'',c'}` casts (the cubical hypotheses), the composite `χ⁻¹_{ab,c} ≫ T(cast) ≫ χ_{a',bc}`
(for `ab = a ≫ b`, `bc = b'' ≫ c'`) is the pasting of `χ⁻¹_{b,c} ≫ T(cast) ≫ χ_{b',c'}` whiskered by `T a` and
`χ⁻¹_{a,b'} ≫ T(cast) ≫ χ_{a',b''}` whiskered by `T c'`, rebracketed by the associators of `C` (`⊗≫`) and
with cast ends. The composites `ab`, `bc` are variables with equations so that they can be substituted.
Proof: substitute; factor the cast `E` of `J` as `α ≫ a ◁ cast ≫ α⁻¹ ≫ cast ▷ c' ≫ α` (casts in a
2-category); rewrite `T.map₂` of it by `map₂_associator`, `map₂_associator_inv`, `map₂_whisker_left`,
`map₂_whisker_right`; the `χ⁻¹ ≫ χ` pairs cancel and the casts normalize. -/
theorem mapComp_pasting_left {x y z w x' y' : J} (a : x ⟶ y) (b : y ⟶ z) (c : z ⟶ w)
    (b' : y ⟶ y') (c' : y' ⟶ w) (a' : x ⟶ x') (b'' : x' ⟶ y')
    (ab : x ⟶ z) (hab : a ≫ b = ab) (bc : x' ⟶ w) (hbc : b'' ≫ c' = bc)
    (qab : T.map (a ≫ b) = T.map a ≫ T.map b) (χab : T.mapComp a b = eqToIso qab)
    (qbc : T.map (b'' ≫ c') = T.map b'' ≫ T.map c') (χbc : T.mapComp b'' c' = eqToIso qbc)
    (e₁ : b ≫ c = b' ≫ c') (e₂ : a ≫ b' = a' ≫ b'')
    (E : ab ≫ c = a' ≫ bc)
    (p₁ : T.map ab ≫ T.map c = (T.map a ≫ T.map b) ≫ T.map c)
    (p₂ : T.map a' ≫ (T.map b'' ≫ T.map c') = T.map a' ≫ T.map bc) :
    (T.mapComp ab c).inv ≫ T.map₂ (eqToHom E) ≫ (T.mapComp a' bc).hom =
      eqToHom p₁ ⊗≫
        T.map a ◁ ((T.mapComp b c).inv ≫ T.map₂ (eqToHom e₁) ≫ (T.mapComp b' c').hom) ⊗≫
        ((T.mapComp a b').inv ≫ T.map₂ (eqToHom e₂) ≫ (T.mapComp a' b'').hom) ▷ T.map c' ⊗≫
        eqToHom p₂ := by
  subst hab hbc
  have hE : eqToHom E = (α_ a b c).hom ≫ a ◁ eqToHom e₁ ≫ (α_ a b' c').inv ≫
      eqToHom e₂ ▷ c' ≫ (α_ a' b'' c').hom := by
    simp [Bicategory.Strict.associator_eqToIso]
  rw [hE]
  simp only [PrelaxFunctor.map₂_comp, T.map₂_associator, map₂_associator_inv, T.map₂_whisker_left,
    T.map₂_whisker_right]
  simp [bicategoricalComp, Bicategory.Strict.associator_eqToIso, χab, χbc]

/-- The mirror of `mapComp_pasting_left` (the engine of GM2 (ii)): with `a ≫ b = a' ≫ b₁`,
`b₁ ≫ c = b' ≫ c'` and `χ_{b,c}`, `χ_{a',b'}` casts, `χ⁻¹_{a,bc} ≫ T(cast) ≫ χ_{ab,c'}` (for `bc = b ≫ c`,
`ab = a' ≫ b'`) is the pasting of `χ⁻¹_{a,b} ≫ T(cast) ≫ χ_{a',b₁}` whiskered by `T c` and
`χ⁻¹_{b₁,c} ≫ T(cast) ≫ χ_{b',c'}` whiskered by `T a'`. Same proof, with the cast of `J` factored as
`α⁻¹ ≫ cast ▷ c ≫ α ≫ a' ◁ cast ≫ α⁻¹`. -/
theorem mapComp_pasting_right {x y z w x' z' : J} (a : x ⟶ y) (b : y ⟶ z) (c : z ⟶ w)
    (a' : x ⟶ x') (b₁ : x' ⟶ z) (b' : x' ⟶ z') (c' : z' ⟶ w)
    (bc : y ⟶ w) (hbc : b ≫ c = bc) (ab : x ⟶ z') (hab : a' ≫ b' = ab)
    (qbc : T.map (b ≫ c) = T.map b ≫ T.map c) (χbc : T.mapComp b c = eqToIso qbc)
    (qab : T.map (a' ≫ b') = T.map a' ≫ T.map b') (χab : T.mapComp a' b' = eqToIso qab)
    (e₁ : a ≫ b = a' ≫ b₁) (e₂ : b₁ ≫ c = b' ≫ c')
    (E : a ≫ bc = ab ≫ c')
    (p₁ : T.map a ≫ T.map bc = T.map a ≫ (T.map b ≫ T.map c))
    (p₂ : (T.map a' ≫ T.map b') ≫ T.map c' = T.map ab ≫ T.map c') :
    (T.mapComp a bc).inv ≫ T.map₂ (eqToHom E) ≫ (T.mapComp ab c').hom =
      eqToHom p₁ ⊗≫
        ((T.mapComp a b).inv ≫ T.map₂ (eqToHom e₁) ≫ (T.mapComp a' b₁).hom) ▷ T.map c ⊗≫
        T.map a' ◁ ((T.mapComp b₁ c).inv ≫ T.map₂ (eqToHom e₂) ≫ (T.mapComp b' c').hom) ⊗≫
        eqToHom p₂ := by
  subst hbc hab
  have hE : eqToHom E = (α_ a b c).inv ≫ eqToHom e₁ ▷ c ≫ (α_ a' b₁ c).hom ≫
      a' ◁ eqToHom e₂ ≫ (α_ a' b' c').inv := by
    simp [Bicategory.Strict.associator_eqToIso]
  rw [hE]
  simp only [PrelaxFunctor.map₂_comp, T.map₂_associator, map₂_associator_inv, T.map₂_whisker_left,
    T.map₂_whisker_right]
  simp [bicategoricalComp, Bicategory.Strict.associator_eqToIso, χab, χbc]

end Cattrace.Pseudofunctor

namespace Cattrace.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] [IsGrayMonoid B]

/-- (GM2) `Σ_{f ⊙ f',k}` is the pasting of `Σ_{f',k}` (whiskered by `f ⊗ U_Y`) and `Σ_{f,k}` (whiskered by
`f' ⊗ U_{Y'}`), the composites rebracketed by the associators of `B` (`⊗≫`) and the ends identified
through the cubical equation `comp_tensorHom_id`. Proof: write the three interchangers as
`χ⁻¹ ≫ ⊗.map₂ (cast) ≫ χ` (`interchanger_hom_eq` of `Gray.InterchangerHom`, `B` being a 2-category) and apply
the pasting lemma
`Cattrace.Pseudofunctor.mapComp_pasting_left` to `T = ⊗` on `B × B` at `a = (f, U_Y)`, `b = (f', U_Y)`,
`c = (U_{X''}, k)`, `b' = (U_{X'}, k)`, `c' = (f', U_{Y'})`, `a' = (U_X, k)`, `b'' = (f, U_{Y'})`, with
`(f ⊙ f', U_Y) = a ⊙ b`, `(f ⊙ f', U_{Y'}) = b'' ⊙ c'` (`B` strict) and the cubical casts
`IsGrayMonoid.tensor_mapComp_id_right` for `χ_{a,b}` and `χ_{b'',c'}`. (The stage-2 plan, in the module
docstring, derived it from the associativity axiom `map₂_associator` of `⊗` at the three triples
`(f, U_Y), (f', U_Y), (U_{X''}, k)`; `(f, U_Y), (U_{X'}, k), (f', U_{Y'})`;
`(U_X, k), (f, U_{Y'}), (f', U_{Y'})`: these are the three triples the pasting lemma uses.) -/
theorem interchanger_comp_left {X X' X'' Y Y' : B} (f : X ⟶ X') (f' : X' ⟶ X'') (k : Y ⟶ Y') :
    (interchanger (f ≫ f') k).hom =
      eqToHom (congrArg (· ≫ (𝟙 X'' ⊗ₘ k)) (comp_tensorHom_id f f' Y)) ⊗≫
        (f ⊗ₘ 𝟙 Y) ◁ (interchanger f' k).hom ⊗≫
        (interchanger f k).hom ▷ (f' ⊗ₘ 𝟙 Y') ⊗≫
        eqToHom (congrArg ((𝟙 X ⊗ₘ k) ≫ ·) (comp_tensorHom_id f f' Y').symm) := by
  simp only [interchanger_hom_eq]
  exact Cattrace.Pseudofunctor.mapComp_pasting_left (tensorFun B)
    (f ×ₘ 𝟙 Y) (f' ×ₘ 𝟙 Y) (𝟙 X'' ×ₘ k) (𝟙 X' ×ₘ k) (f' ×ₘ 𝟙 Y') (𝟙 X ×ₘ k) (f ×ₘ 𝟙 Y')
    ((f ≫ f') ×ₘ 𝟙 Y) (Prod.hom_ext rfl (Category.id_comp (𝟙 Y)))
    ((f ≫ f') ×ₘ 𝟙 Y') (Prod.hom_ext rfl (Category.id_comp (𝟙 Y')))
    _ (IsGrayMonoid.tensor_mapComp_id_right f f' Y)
    _ (IsGrayMonoid.tensor_mapComp_id_right f f' Y') _ _ _ _ _

/-- (GM2) `Σ_{f,k ⊙ k'}` is the pasting of `Σ_{f,k}` (whiskered by `U_{X'} ⊗ k'`) and `Σ_{f,k'}`
(whiskered by `U_X ⊗ k`), with the ends identified through `id_tensorHom_comp`. Proof: the mirror of
`interchanger_comp_left`, by `Cattrace.Pseudofunctor.mapComp_pasting_right` at `a = (f, U_Y)`,
`b = (U_{X'}, k)`, `c = (U_{X'}, k')`, `a' = (U_X, k)`, `b₁ = (f, U_{Y'})`, `b' = (U_X, k')`,
`c' = (f, U_{Y''})`, with the cubical casts `IsGrayMonoid.tensor_mapComp_id_left`. -/
theorem interchanger_comp_right {X X' Y Y' Y'' : B} (f : X ⟶ X') (k : Y ⟶ Y') (k' : Y' ⟶ Y'') :
    (interchanger f (k ≫ k')).hom =
      eqToHom (congrArg ((f ⊗ₘ 𝟙 Y) ≫ ·) (id_tensorHom_comp X' k k')) ⊗≫
        (interchanger f k).hom ▷ (𝟙 X' ⊗ₘ k') ⊗≫
        (𝟙 X ⊗ₘ k) ◁ (interchanger f k').hom ⊗≫
        eqToHom (congrArg (· ≫ (f ⊗ₘ 𝟙 Y'')) (id_tensorHom_comp X k k').symm) := by
  simp only [interchanger_hom_eq]
  exact Cattrace.Pseudofunctor.mapComp_pasting_right (tensorFun B)
    (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ k) (𝟙 X' ×ₘ k') (𝟙 X ×ₘ k) (f ×ₘ 𝟙 Y') (𝟙 X ×ₘ k') (f ×ₘ 𝟙 Y'')
    (𝟙 X' ×ₘ (k ≫ k')) (Prod.hom_ext (Category.id_comp (𝟙 X')) rfl)
    (𝟙 X ×ₘ (k ≫ k')) (Prod.hom_ext (Category.id_comp (𝟙 X)) rfl)
    _ (IsGrayMonoid.tensor_mapComp_id_left X' k k')
    _ (IsGrayMonoid.tensor_mapComp_id_left X k k') _ _ _ _ _

end Cattrace.MonoidalBicategory
