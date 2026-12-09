import Cattrace.Bicategory.Monoidal.Braided
import Cattrace.Bicategory.VariationOfModification
import Cattrace.Bicategory.Monoidal.ModificationAxioms

/-!
# The naturality of the braiding at a tensor 1-cell

DAG node `lem_braiding_naturality_tensor_factor`. In a braided monoidal bicategory
(`Cattrace.BraidedMonoidalBicategory`, Campbell–Ponto Definition 6.10 following Stay, `ccb.tex` lines
1106-1941), the pseudonaturality 2-cell of the braiding `b` at a tensor 1-cell `f ⊗ U_W`, `U_W ⊗ f` (in
either argument of `b`) equals the single-strand 2-cell `b_{(f,U_Y)}` (resp. `b_{(U_Y,f)}`) whiskered by
`W`, conjugated by the variation of the hexagon modification `S` (a tensor in the first argument of
`b`) or `R` (second argument) that opens the block crossing into its elementary crossings, the
naturality 2-cells of `a` and `a^•`, and one exchange of `f` with a crossing of unit strands.

The content is the modification axiom of Stay's hexagon modifications (`ccb.tex` lines 1122-1180,
"invertible modifications"; `hexagonS_naturality`, `hexagonR_naturality` of
`Cattrace.BraidedMonoidalBicategoryHexStruct`) together with the modification axioms of the unit and
counit of the associator, transported to the variations `Ŝ`, `R̂` (`lem_variation_of_modification`) and
written out at the 1-cells `(f, U_W, U_Y)`, `(U_W, f, U_Y)`, `(U_Y, f, U_W)`, `(U_Y, U_W, f)` of `B³`.
In the quasistrict model it is Crans's axiom on the braiding's naturality at `f ⊗ W`
(`literature/crans-braidings-syllepses-symmetries`, Section 5.3-5.4).

## Main declarations

* The node's `Ŝ_{X,Y,Z} : b_{X⊗Y,Z} ≅ a_{X,Y,Z} ⊙ (X ⊗ b_{Y,Z}) ⊙ a^•_{X,Z,Y} ⊙ (b_{X,Z} ⊗ Y) ⊙ a_{Z,X,Y}`,
  the variation (V1) then (V3) of `S_{X,Y,Z}` (`hexSVarFirst` followed by `varSrcLast`), is
  `Cattrace.BraidedMonoidalBicategory.hexSVar₁ X Y Z` of `Cattrace.Bicategory.Monoidal.Braided` (also the
  `S_1` of node `lem_three_block_braiding_modification`); the node's `R̂` is `hexRVar₁`. This module declares
  no definition of its own.
* `braidNat_tensor_fst_right`, `braidNat_tensor_fst_left`, `braidNat_tensor_snd_right`,
  `braidNat_tensor_snd_left`: the four forms (a)-(d) of the node, as equations of 2-cells.

## Conventions

As in `Cattrace.Bicategory.Monoidal.Basic` and `Braided`: composition diagrammatic (`f ≫ g` is "`f` then
`g`"), `X ⊗ Y`, `f ⊗ₘ g`, `U_X = 𝟙 X`, naturality 2-isomorphisms in Mathlib's direction
`F f ≫ σ_Y ≅ σ_X ≫ G f` (`braidNat f g : (f ⊗ₘ g) ≫ b ≅ b ≫ (g ⊗ₘ f)`, `assocNat`, `assocInvNat`);
"`n ⊗ k`", "`k ⊗ n`" of the node are `whiskerNatRight n k`, `whiskerNatLeft k n`; the composites are glued
with `⊗≫`, which inserts only the associators and unitors of `B`; every constraint cell of `⊗` is inside
the named cells (`whiskerNatLeft/Right` contain the tensorator, `braidNat (𝟙 W) (𝟙 Y)` is the unit
constraints by `StrongTrans.naturality_id`).

## Edge cases checked

The four statements specialize (`f := 𝟙 X`; `W := unitObj B`) to well-typed equations whose two sides
are coherence 2-cells between the same 1-cells (the left side a naturality cell of `b` at a unit
1-cell, the right side `Ŝ`, `Ŝ⁻¹` at the same objects around unit-constraint cells), as expected; the
specializations compile (checked in the sandbox).
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStructWeak B]

section Variations

/-! The modification axioms of the variations `S'_1 = hexSVarFirst` and `Ŝ = hexSVar₁`, and of
`varSrcFirst (assocCounit X Y Z) (hexR X Y Z)` and `R̂ = hexRVar₁`, at a 1-cell `(f, g, h)` of `B³`
(proof step 2 of `lem_braiding_naturality_tensor_factor`), in the componentwise calculus `IsModif` of
`Cattrace.Bicategory.ComponentModification`: each variation is the composite of a unitor, a whiskered
unit or counit of `a` (`assocUnit_isModif`, `assocCounit_isModif`), an associator and the whiskered
hexagon modification (`hexS_isModif`, `hexR_isModif`), and every factor satisfies the axiom between the
matching `compNat` squares (`lem_variation_of_modification`, componentwise). -/

variable {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')

theorem hexSVarFirst_isModif :
    IsModif (compNat (braidNat (f ⊗ₘ g) h) (assocInvNat h f g))
      (compNat (assocNat f g h) (hexSTgtNat f g h))
      (hexSVarFirst X' Y' Z').hom (hexSVarFirst X Y Z).hom := by
  unfold hexSVarFirst varSrcFirst
  exact (IsModif.leftUnitor_inv _).comp (((assocUnit_isModif f g h).whiskerRight _).comp
    ((IsModif.associator _ _ _).comp ((hexS_isModif f g h).whiskerLeft _)))

theorem hexSVar₁_isModif :
    IsModif (braidNat (f ⊗ₘ g) h)
      (compNat (assocNat f g h) (compNat (whiskerNatLeft f (braidNat g h))
        (compNat (assocInvNat f h g) (compNat (whiskerNatRight (braidNat f h) g) (assocNat h f g)))))
      (hexSVar₁ X' Y' Z').hom (hexSVar₁ X Y Z).hom := by
  have hv : IsModif (braidNat (f ⊗ₘ g) h)
      (compNat (compNat (assocNat f g h) (hexSTgtNat f g h)) (assocNat h f g))
      (varSrcLast (assocCounit Z' X' Y').symm (hexSVarFirst X' Y' Z')).hom
      (varSrcLast (assocCounit Z X Y).symm (hexSVarFirst X Y Z)).hom := by
    unfold varSrcLast
    exact (IsModif.rightUnitor_inv _).comp (((assocCounit_isModif h f g).symm.whiskerLeft _).comp
      ((IsModif.associator_inv _ _ _).comp ((hexSVarFirst_isModif f g h).whiskerRight _)))
  unfold hexSVar₁
  refine IsModif.bicategoricalIsoComp hv ?_ (IsModif.id _)
  unfold IsModif
  simp only [compNat_hom, hexSTgtNat]
  bicategory

theorem hexRVarFirst_isModif :
    IsModif (compNat (braidNat f (g ⊗ₘ h)) (assocNat g h f))
      (compNat (assocInvNat f g h) (hexRTgtNat f g h))
      (varSrcFirst (assocCounit X' Y' Z') (hexR X' Y' Z')).hom
      (varSrcFirst (assocCounit X Y Z) (hexR X Y Z)).hom := by
  unfold varSrcFirst
  exact (IsModif.leftUnitor_inv _).comp (((assocCounit_isModif f g h).symm.whiskerRight _).comp
    ((IsModif.associator _ _ _).comp ((hexR_isModif f g h).whiskerLeft _)))

theorem hexRVar₁_isModif :
    IsModif (braidNat f (g ⊗ₘ h))
      (compNat (assocInvNat f g h) (compNat (whiskerNatRight (braidNat f g) h)
        (compNat (assocNat g f h) (compNat (whiskerNatLeft g (braidNat f h)) (assocInvNat g h f)))))
      (hexRVar₁ X' Y' Z').hom (hexRVar₁ X Y Z).hom := by
  have hv : IsModif (braidNat f (g ⊗ₘ h))
      (compNat (compNat (assocInvNat f g h) (hexRTgtNat f g h)) (assocInvNat g h f))
      (varSrcLast (assocUnit Y' Z' X') (varSrcFirst (assocCounit X' Y' Z') (hexR X' Y' Z'))).hom
      (varSrcLast (assocUnit Y Z X) (varSrcFirst (assocCounit X Y Z) (hexR X Y Z))).hom := by
    unfold varSrcLast
    exact (IsModif.rightUnitor_inv _).comp (((assocUnit_isModif g h f).whiskerLeft _).comp
      ((IsModif.associator_inv _ _ _).comp ((hexRVarFirst_isModif f g h).whiskerRight _)))
  unfold hexRVar₁
  refine IsModif.bicategoricalIsoComp hv ?_ (IsModif.id _)
  unfold IsModif
  simp only [compNat_hom, hexRTgtNat]
  bicategory

end Variations

/-- Form (a) of `lem_braiding_naturality_tensor_factor`: the pseudonaturality 2-cell of the braiding at
`(f ⊗ U_W, U_Y)`,
`b_{(f⊗U_W,U_Y)} : ((f ⊗ U_W) ⊗ U_Y) ⊙ b_{X'⊗W,Y} ⇒ b_{X⊗W,Y} ⊙ (U_Y ⊗ (f ⊗ U_W))`, equals the composite
(a1) `((f ⊗ U_W) ⊗ U_Y) ◁ Ŝ_{X',W,Y}`; (a2) `a_{(f,U_W,U_Y)}`; (a3) `f ⊗ b_{(U_W,U_Y)}`, the exchange of
`f` with the crossing `b_{W,Y}` (`whiskerNatLeft f (braidNat (𝟙 W) (𝟙 Y))`; `braidNat (𝟙 W) (𝟙 Y)` is
the unit constraints `ι_{W,Y}`, `ι_{Y,W}` with unitors, by `StrongTrans.naturality_id`); (a4)
`(a^•)_{(f,U_Y,U_W)}`; (a5) `b_{(f,U_Y)} ⊗ U_W` (`whiskerNatRight`); (a6) `a_{(U_Y,f,U_W)}`; (a7)
`Ŝ_{X,W,Y}⁻¹ ▷ (U_Y ⊗ (f ⊗ U_W))`, each whiskered by the factors it does not touch, `⊗≫` inserting the
associators of `B`.

**Proof (node steps 1-4).** `S` is a modification from `(a^• ∘ 1) ⊙ (b ∘ (⊗ × 1)) ⊙ (a^• ∘ p)` to
`(⊗ ∘ (1 × b)) ⊙ (a^• ∘ p') ⊙ (⊗ ∘ (b × 1))` (`hexagonS_naturality`), and its variation `Ŝ`
(`hexSVar₁`, `Cattrace.Bicategory.Monoidal.Braided`) along the pseudonatural adjoint equivalences `a^• ∘ 1`,
`a^• ∘ p` is an invertible modification from `𝐛₁ := b ∘ (⊗ × 1)` to `(a ∘ 1) ⊙ (⊗ ∘ (1 × b)) ⊙ (a^• ∘ p') ⊙ (⊗ ∘ (b × 1)) ⊙ (a ∘ p)`
(`lem_variation_of_modification`, with the unit and counit of `a` as modifications,
`def_pseudonatural_adjoint_equivalence`). Its modification axiom (`Modification.naturality`) at the
1-cell `φ = (f, U_W, U_Y)` of `B³` reads `(F ◁ Ŝ_{X',W,Y}) ≫ T_φ = (𝐛₁)_φ ≫ (Ŝ_{X,W,Y} ▷ G)` with
`F = (f ⊗ U_W) ⊗ U_Y`, `G = U_Y ⊗ (f ⊗ U_W)`, `(𝐛₁)_φ = b_{(f⊗U_W,U_Y)}` (pre-whiskering), and `T_φ` the
naturality 2-cell of the target composite, which by the definitions of the naturality cells of
vertical composites (`compNat`), pre-whiskerings (`a_{(f,U_W,U_Y)}`, `(a^•)_{(f,U_Y,U_W)}`,
`a_{(U_Y,f,U_W)}`) and post-whiskerings by `⊗` (`whiskerNatLeft`, `whiskerNatRight`;
`def_pseudonatural_transformation_whisker`, `def_pseudonatural_transformation_prod`) is the composite
of (a2)-(a6) (it is `compNat (assocNat f (𝟙 W) (𝟙 Y)) (compNat (hexSTgtNat f (𝟙 W) (𝟙 Y))
(assocNat (𝟙 Y) f (𝟙 W)))`). Composing with `Ŝ_{X,W,Y}⁻¹ ▷ G` gives the equation. No triangle identity
and no mate between the cells of `a` and `a^•` is used. Source: Stay, `ccb.tex` lines 1122-1180
(`S` is an invertible modification) and 624-631, 700-702 (the adjoint equivalence `a`); the instance is
the agent's (node `proof_source`). -/
theorem braidNat_tensor_fst_right {X X' : B} (f : X ⟶ X') (W Y : B) :
    (braidNat (f ⊗ₘ 𝟙 W) (𝟙 Y)).hom =
      𝟙 (((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ≫ braid (X' ⊗ W) Y) ⊗≫
        ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ◁ (hexSVar₁ X' W Y).hom ⊗≫
        (assocNat f (𝟙 W) (𝟙 Y)).hom ▷
          ((𝟙 X' ⊗ₘ braid W Y) ≫ assocInv X' Y W ≫ (braid X' Y ⊗ₘ 𝟙 W) ≫ assoc Y X' W) ⊗≫
        assoc X W Y ◁ ((whiskerNatLeft f (braidNat (𝟙 W) (𝟙 Y))).hom ▷
          (assocInv X' Y W ≫ (braid X' Y ⊗ₘ 𝟙 W) ≫ assoc Y X' W)) ⊗≫
        assoc X W Y ◁ (𝟙 X ⊗ₘ braid W Y) ◁ ((assocInvNat f (𝟙 Y) (𝟙 W)).hom ▷
          ((braid X' Y ⊗ₘ 𝟙 W) ≫ assoc Y X' W)) ⊗≫
        assoc X W Y ◁ (𝟙 X ⊗ₘ braid W Y) ◁ assocInv X Y W ◁
          ((whiskerNatRight (braidNat f (𝟙 Y)) (𝟙 W)).hom ▷ assoc Y X' W) ⊗≫
        assoc X W Y ◁ (𝟙 X ⊗ₘ braid W Y) ◁ assocInv X Y W ◁ (braid X Y ⊗ₘ 𝟙 W) ◁
          (assocNat (𝟙 Y) f (𝟙 W)).hom ⊗≫
        (hexSVar₁ X W Y).inv ▷ (𝟙 Y ⊗ₘ (f ⊗ₘ 𝟙 W)) ⊗≫
        𝟙 (braid (X ⊗ W) Y ≫ (𝟙 Y ⊗ₘ (f ⊗ₘ 𝟙 W))) := by
  have H := (hexSVar₁_isModif f (𝟙 W) (𝟙 Y)).eq
  rw [(Iso.eq_comp_inv (whiskerRightIso (hexSVar₁ X W Y) (𝟙 Y ⊗ₘ (f ⊗ₘ 𝟙 W)))).mpr H.symm]
  simp only [compNat_hom, whiskerRightIso_inv]
  bicategory

/-- Form (b) of `lem_braiding_naturality_tensor_factor`: the pseudonaturality 2-cell of the braiding at
`(U_W ⊗ f, U_Y)`, `b_{(U_W⊗f,U_Y)} : ((U_W ⊗ f) ⊗ U_Y) ⊙ b_{W⊗X',Y} ⇒ b_{W⊗X,Y} ⊙ (U_Y ⊗ (U_W ⊗ f))`,
equals the composite `((U_W ⊗ f) ⊗ U_Y) ◁ Ŝ_{W,X',Y}`; `a_{(U_W,f,U_Y)}`; `U_W ⊗ b_{(f,U_Y)}`
(`whiskerNatLeft (𝟙 W) (braidNat f (𝟙 Y))`, the single-strand crossing whiskered by `W`);
`(a^•)_{(U_W,U_Y,f)}`; `b_{(U_W,U_Y)} ⊗ f` (`whiskerNatRight (braidNat (𝟙 W) (𝟙 Y)) f`, the exchange of
`f` with the crossing `b_{W,Y}`, unit constraints by `StrongTrans.naturality_id`); `a_{(U_Y,U_W,f)}`;
`Ŝ_{W,X,Y}⁻¹ ▷ (U_Y ⊗ (U_W ⊗ f))`.

**Proof (node steps 1, 2, 5).** The same modification `Ŝ` as in `braidNat_tensor_fst_right`, whose
modification axiom at the 1-cell `(U_W, f, U_Y)` of `B³` (components at `(W, X, Y)`, `(W, X', Y)`) is
`(F ◁ Ŝ_{W,X',Y}) ≫ T = b_{(U_W⊗f,U_Y)} ≫ (Ŝ_{W,X,Y} ▷ G)` with `T = compNat (assocNat (𝟙 W) f (𝟙 Y))
(compNat (hexSTgtNat (𝟙 W) f (𝟙 Y)) (assocNat (𝟙 Y) (𝟙 W) f))`, the composite of the five middle cells;
compose with `Ŝ_{W,X,Y}⁻¹ ▷ G`. Sources as in `braidNat_tensor_fst_right`. -/
theorem braidNat_tensor_fst_left {X X' : B} (f : X ⟶ X') (W Y : B) :
    (braidNat (𝟙 W ⊗ₘ f) (𝟙 Y)).hom =
      𝟙 (((𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 Y) ≫ braid (W ⊗ X') Y) ⊗≫
        ((𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 Y) ◁ (hexSVar₁ W X' Y).hom ⊗≫
        (assocNat (𝟙 W) f (𝟙 Y)).hom ▷
          ((𝟙 W ⊗ₘ braid X' Y) ≫ assocInv W Y X' ≫ (braid W Y ⊗ₘ 𝟙 X') ≫ assoc Y W X') ⊗≫
        assoc W X Y ◁ ((whiskerNatLeft (𝟙 W) (braidNat f (𝟙 Y))).hom ▷
          (assocInv W Y X' ≫ (braid W Y ⊗ₘ 𝟙 X') ≫ assoc Y W X')) ⊗≫
        assoc W X Y ◁ (𝟙 W ⊗ₘ braid X Y) ◁ ((assocInvNat (𝟙 W) (𝟙 Y) f).hom ▷
          ((braid W Y ⊗ₘ 𝟙 X') ≫ assoc Y W X')) ⊗≫
        assoc W X Y ◁ (𝟙 W ⊗ₘ braid X Y) ◁ assocInv W Y X ◁
          ((whiskerNatRight (braidNat (𝟙 W) (𝟙 Y)) f).hom ▷ assoc Y W X') ⊗≫
        assoc W X Y ◁ (𝟙 W ⊗ₘ braid X Y) ◁ assocInv W Y X ◁ (braid W Y ⊗ₘ 𝟙 X) ◁
          (assocNat (𝟙 Y) (𝟙 W) f).hom ⊗≫
        (hexSVar₁ W X Y).inv ▷ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ f)) ⊗≫
        𝟙 (braid (W ⊗ X) Y ≫ (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ f))) := by
  have H := (hexSVar₁_isModif (𝟙 W) f (𝟙 Y)).eq
  rw [(Iso.eq_comp_inv (whiskerRightIso (hexSVar₁ W X Y) (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ f)))).mpr H.symm]
  simp only [compNat_hom, whiskerRightIso_inv]
  bicategory

/-- Form (c) of `lem_braiding_naturality_tensor_factor`: the pseudonaturality 2-cell of the braiding at
`(U_Y, f ⊗ U_W)`, `b_{(U_Y,f⊗U_W)} : (U_Y ⊗ (f ⊗ U_W)) ⊙ b_{Y,X'⊗W} ⇒ b_{Y,X⊗W} ⊙ ((f ⊗ U_W) ⊗ U_Y)`,
equals the composite `(U_Y ⊗ (f ⊗ U_W)) ◁ R̂_{Y,X',W}` (`hexRVar₁ Y X' W`, the variation (V1), (V3) of
`R_{Y,X',W}` opening `b_{Y,X'⊗W}`); `(a^•)_{(U_Y,f,U_W)}`; `b_{(U_Y,f)} ⊗ U_W` (`whiskerNatRight`);
`a_{(f,U_Y,U_W)}`; `f ⊗ b_{(U_Y,U_W)}` (`whiskerNatLeft f (braidNat (𝟙 Y) (𝟙 W))`, the exchange, unit
constraints by `StrongTrans.naturality_id`); `(a^•)_{(f,U_W,U_Y)}`; `R̂_{Y,X,W}⁻¹ ▷ ((f ⊗ U_W) ⊗ U_Y)`.

**Proof (node steps 1, 2, 6).** `R` is a modification from `(a ∘ 1) ⊙ (b ∘ (1 × ⊗)) ⊙ (a ∘ q)` to
`(⊗ ∘ (b × 1)) ⊙ (a ∘ q') ⊙ (⊗ ∘ (1 × b))` (`hexagonR_naturality`); its variation `R̂` (`hexRVar₁`)
along the pseudonatural adjoint equivalences `a ∘ 1`, `a ∘ q` is an invertible modification from
`𝐛₂ := b ∘ (1 × ⊗)` to `(a^• ∘ 1) ⊙ (⊗ ∘ (b × 1)) ⊙ (a ∘ q') ⊙ (⊗ ∘ (1 × b)) ⊙ (a^• ∘ q)`
(`lem_variation_of_modification`). Its modification axiom at `(U_Y, f, U_W)` is
`(F ◁ R̂_{Y,X',W}) ≫ T = b_{(U_Y,f⊗U_W)} ≫ (R̂_{Y,X,W} ▷ G)` with
`T = compNat (assocInvNat (𝟙 Y) f (𝟙 W)) (compNat (hexRTgtNat (𝟙 Y) f (𝟙 W)) (assocInvNat f (𝟙 W) (𝟙 Y)))`,
the composite of the five middle cells; compose with `R̂_{Y,X,W}⁻¹ ▷ G`. Source: Stay, `ccb.tex` lines
1122-1160 (`R`), 624-631, 700-702; the instance is the agent's. -/
theorem braidNat_tensor_snd_right {X X' : B} (f : X ⟶ X') (W Y : B) :
    (braidNat (𝟙 Y) (f ⊗ₘ 𝟙 W)).hom =
      𝟙 ((𝟙 Y ⊗ₘ (f ⊗ₘ 𝟙 W)) ≫ braid Y (X' ⊗ W)) ⊗≫
        (𝟙 Y ⊗ₘ (f ⊗ₘ 𝟙 W)) ◁ (hexRVar₁ Y X' W).hom ⊗≫
        (assocInvNat (𝟙 Y) f (𝟙 W)).hom ▷
          ((braid Y X' ⊗ₘ 𝟙 W) ≫ assoc X' Y W ≫ (𝟙 X' ⊗ₘ braid Y W) ≫ assocInv X' W Y) ⊗≫
        assocInv Y X W ◁ ((whiskerNatRight (braidNat (𝟙 Y) f) (𝟙 W)).hom ▷
          (assoc X' Y W ≫ (𝟙 X' ⊗ₘ braid Y W) ≫ assocInv X' W Y)) ⊗≫
        assocInv Y X W ◁ (braid Y X ⊗ₘ 𝟙 W) ◁ ((assocNat f (𝟙 Y) (𝟙 W)).hom ▷
          ((𝟙 X' ⊗ₘ braid Y W) ≫ assocInv X' W Y)) ⊗≫
        assocInv Y X W ◁ (braid Y X ⊗ₘ 𝟙 W) ◁ assoc X Y W ◁
          ((whiskerNatLeft f (braidNat (𝟙 Y) (𝟙 W))).hom ▷ assocInv X' W Y) ⊗≫
        assocInv Y X W ◁ (braid Y X ⊗ₘ 𝟙 W) ◁ assoc X Y W ◁ (𝟙 X ⊗ₘ braid Y W) ◁
          (assocInvNat f (𝟙 W) (𝟙 Y)).hom ⊗≫
        (hexRVar₁ Y X W).inv ▷ ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y) ⊗≫
        𝟙 (braid Y (X ⊗ W) ≫ ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y)) := by
  have H := (hexRVar₁_isModif (𝟙 Y) f (𝟙 W)).eq
  rw [(Iso.eq_comp_inv (whiskerRightIso (hexRVar₁ Y X W) ((f ⊗ₘ 𝟙 W) ⊗ₘ 𝟙 Y))).mpr H.symm]
  simp only [compNat_hom, whiskerRightIso_inv]
  bicategory

/-- Form (d) of `lem_braiding_naturality_tensor_factor`: the pseudonaturality 2-cell of the braiding at
`(U_Y, U_W ⊗ f)`, `b_{(U_Y,U_W⊗f)} : (U_Y ⊗ (U_W ⊗ f)) ⊙ b_{Y,W⊗X'} ⇒ b_{Y,W⊗X} ⊙ ((U_W ⊗ f) ⊗ U_Y)`,
equals the composite `(U_Y ⊗ (U_W ⊗ f)) ◁ R̂_{Y,W,X'}`; `(a^•)_{(U_Y,U_W,f)}`; `b_{(U_Y,U_W)} ⊗ f`
(`whiskerNatRight (braidNat (𝟙 Y) (𝟙 W)) f`, the exchange of `f` with the crossing `b_{Y,W}`, unit
constraints by `StrongTrans.naturality_id`); `a_{(U_W,U_Y,f)}`; `U_W ⊗ b_{(U_Y,f)}`
(`whiskerNatLeft (𝟙 W) (braidNat (𝟙 Y) f)`); `(a^•)_{(U_W,f,U_Y)}`; `R̂_{Y,W,X}⁻¹ ▷ ((U_W ⊗ f) ⊗ U_Y)`.

**Proof (node steps 1, 2, 6).** The modification `R̂` of `braidNat_tensor_snd_right` at the 1-cell
`(U_Y, U_W, f)` of `B³`: `(F ◁ R̂_{Y,W,X'}) ≫ T = b_{(U_Y,U_W⊗f)} ≫ (R̂_{Y,W,X} ▷ G)` with
`T = compNat (assocInvNat (𝟙 Y) (𝟙 W) f) (compNat (hexRTgtNat (𝟙 Y) (𝟙 W) f) (assocInvNat (𝟙 W) f (𝟙 Y)))`;
compose with `R̂_{Y,W,X}⁻¹ ▷ G`. Sources as in `braidNat_tensor_snd_right`. -/
theorem braidNat_tensor_snd_left {X X' : B} (f : X ⟶ X') (W Y : B) :
    (braidNat (𝟙 Y) (𝟙 W ⊗ₘ f)).hom =
      𝟙 ((𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ f)) ≫ braid Y (W ⊗ X')) ⊗≫
        (𝟙 Y ⊗ₘ (𝟙 W ⊗ₘ f)) ◁ (hexRVar₁ Y W X').hom ⊗≫
        (assocInvNat (𝟙 Y) (𝟙 W) f).hom ▷
          ((braid Y W ⊗ₘ 𝟙 X') ≫ assoc W Y X' ≫ (𝟙 W ⊗ₘ braid Y X') ≫ assocInv W X' Y) ⊗≫
        assocInv Y W X ◁ ((whiskerNatRight (braidNat (𝟙 Y) (𝟙 W)) f).hom ▷
          (assoc W Y X' ≫ (𝟙 W ⊗ₘ braid Y X') ≫ assocInv W X' Y)) ⊗≫
        assocInv Y W X ◁ (braid Y W ⊗ₘ 𝟙 X) ◁ ((assocNat (𝟙 W) (𝟙 Y) f).hom ▷
          ((𝟙 W ⊗ₘ braid Y X') ≫ assocInv W X' Y)) ⊗≫
        assocInv Y W X ◁ (braid Y W ⊗ₘ 𝟙 X) ◁ assoc W Y X ◁
          ((whiskerNatLeft (𝟙 W) (braidNat (𝟙 Y) f)).hom ▷ assocInv W X' Y) ⊗≫
        assocInv Y W X ◁ (braid Y W ⊗ₘ 𝟙 X) ◁ assoc W Y X ◁ (𝟙 W ⊗ₘ braid Y X) ◁
          (assocInvNat (𝟙 W) f (𝟙 Y)).hom ⊗≫
        (hexRVar₁ Y W X).inv ▷ ((𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 Y) ⊗≫
        𝟙 (braid Y (W ⊗ X) ≫ ((𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 Y)) := by
  have H := (hexRVar₁_isModif (𝟙 Y) (𝟙 W) f).eq
  rw [(Iso.eq_comp_inv (whiskerRightIso (hexRVar₁ Y W X) ((𝟙 W ⊗ₘ f) ⊗ₘ 𝟙 Y))).mpr H.symm]
  simp only [compNat_hom, whiskerRightIso_inv]
  bicategory

end BraidedMonoidalBicategory

end Cattrace
