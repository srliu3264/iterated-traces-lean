import Cattrace.Bicategory.Monoidal.Braided

/-!
# Strict braided monoidal functors

DAG node `def_strict_braided_monoidal_functor`: Gurski, *Loop spaces, and coherence for monoidal and
braided monoidal bicategories* (`literature/gurski-loop-spaces-coherence/src/advbmb2rev.tex`),
Section 4.1, line 1312: "the category of braided monoidal bicategories and strict braided monoidal
functors between them; these functors have underlying functors of bicategories which are strict, and
also strictly preserve all of the braided monoidal structure" (the monoidal case at line 1297, the
`Gray`-functors at line 1260; the free braided monoidal bicategory is left adjoint to the forgetful
functor to `Bicat_s`, Proposition 20, line 1315). The paper (Campbell–Ponto) and Stay do not use the
notion; it is the morphism of the category `BrMonBicat_s` through which the coherence theorem is
applied (`gurski_defn_free_braided_monoidal_bicategory`, `gurski_cor_unique_iso_free_braided`).

## Design

`Cattrace.StrictBraidedMonoidalFunctor B B'` extends Mathlib's `StrictPseudofunctor B B'` (a
pseudofunctor whose unit and composition constraints are `eqToIso` of equalities, so `E(U_X) = U_{EX}`,
`E(f ⊙ g) = E f ⊙ E g`, and `E` carries the associator and unitors of `B` for `⊙` to those of `B'`,
Mathlib's `map₂_associator`, `map₂_left_unitor`, `map₂_right_unitor`) by one field per piece of the
braided monoidal structure: the equalities of 0-cells `E(I) = I'`, `E(X ⊗ Y) = E X ⊗' E Y`, and for
every 1-cell and 2-cell of the structure the statement that `E` of it *is* the corresponding cell of
`B'` at the image objects.

**Why `HEq`.** `E(b_{X,Y}) : E(X ⊗ Y) ⟶ E(Y ⊗ X)` and `b'_{EX,EY} : EX ⊗' EY ⟶ EY ⊗' EX` live in
hom-types that are equal only through the propositional equalities `map_tensorObj`, so "equal on the
nose" is heterogeneous equality `HEq`, the transport along those equalities. The alternative,
conjugating by the 1-cells `eqToHom (map_tensorObj ..)` (`Mathlib/CategoryTheory/Bicategory/EqToHom.lean`),
is not an equality in a bicategory: `𝟙 ≫ s ≫ 𝟙 ≠ s` there, so even the identity functor would fail
such an equation. With `HEq`, the identity functor is strict braided monoidal by `HEq.rfl`
(`StrictBraidedMonoidalFunctor.id`), and a user turns the fields into equations by `subst` on the
object equalities, or with the congruence lemmas `Cattrace.heq_comp`, `heq_vcomp`,
`heq_whiskerLeft`, `heq_whiskerRight`, `heq_map`, `heq_map₂`, `heq_map₂_inv` of this file: they say
that composites, whiskerings and images of heterogeneously equal cells are heterogeneously equal, so
the image under `E` of a composite of constraint cells of `B` is, by `StrictPseudofunctor.map_comp`,
`map₂_comp`, `map₂_whisker_left`, `map₂_whisker_right` and these lemmas, the same composite of the
constraint cells of `B'` (the node's "consequence"). For a 2-isomorphism only the `hom` is stated; the
`inv` follows by `heq_map₂_inv`.

The fields are exactly the node's list, plus the naturality 2-cells of the adjoint inverses `a^•`,
`L^•`, `R^•` (`assocInvNat`, `(lunitEquiv B).inv.naturality`, `(runitEquiv B).inv.naturality`), which
the node lists for `b^•` but omits for `a^•`, `L^•`, `R^•` although they are data of the pseudonatural
adjoint equivalences (`Cattrace.Pseudofunctor.AdjEquiv`) in the same way; see the node's "every
constraint cell". Composition of strict braided monoidal functors is not provided (see the report).

## Conventions

As in `Cattrace.Bicategory.Monoidal.Basic` and `Braided`: composition diagrammatic, `X ⊗ Y`, `f ⊗ₘ g`,
naturality 2-isomorphisms in Mathlib's direction; `B'` carries the primed structure, written with the
same names (`assoc`, `braid`, ...) at the image objects `obj X`.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace

/-! ### Heterogeneous equality of cells across equal objects -/

section HEqTools

variable {C : Type u} [Bicategory.{w, v} C]

/-- Composites of heterogeneously equal 1-cells over equal objects are heterogeneously equal. -/
theorem heq_comp {a b c a' b' c' : C} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst ha hb hc; cases hf; cases hg; rfl

/-- Vertical composites of heterogeneously equal 2-cells over equal objects and heterogeneously
equal 1-cells are heterogeneously equal. -/
theorem heq_vcomp {a b a' b' : C} {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'} {η : f ⟶ g} {θ : g ⟶ h}
    {η' : f' ⟶ g'} {θ' : g' ⟶ h'} (ha : a = a') (hb : b = b') (hf : HEq f f') (hg : HEq g g')
    (hh : HEq h h') (hη : HEq η η') (hθ : HEq θ θ') : HEq (η ≫ θ) (η' ≫ θ') := by
  subst ha hb; cases hf; cases hg; cases hh; cases hη; cases hθ; rfl

/-- Left whiskerings of heterogeneously equal cells are heterogeneously equal. -/
theorem heq_whiskerLeft {a b c a' b' c' : C} {f : a ⟶ b} {g h : b ⟶ c} {f' : a' ⟶ b'}
    {g' h' : b' ⟶ c'} {η : g ⟶ h} {η' : g' ⟶ h'} (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') (hη : HEq η η') :
    HEq (f ◁ η) (f' ◁ η') := by
  subst ha hb hc; cases hf; cases hg; cases hh; cases hη; rfl

/-- Right whiskerings of heterogeneously equal cells are heterogeneously equal. -/
theorem heq_whiskerRight {a b c a' b' c' : C} {f g : a ⟶ b} {h : b ⟶ c} {f' g' : a' ⟶ b'}
    {h' : b' ⟶ c'} {η : f ⟶ g} {η' : f' ⟶ g'} (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') (hη : HEq η η') :
    HEq (η ▷ h) (η' ▷ h') := by
  subst ha hb hc; cases hf; cases hg; cases hh; cases hη; rfl

variable {D : Type u'} [Bicategory.{w', v'} D]

/-- A prelax functor carries heterogeneously equal 1-cells over equal objects to heterogeneously
equal 1-cells. -/
theorem heq_map (F : PrelaxFunctor C D) {a b a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}
    (ha : a = a') (hb : b = b') (hf : HEq f f') : HEq (F.map f) (F.map f') := by
  subst ha hb; cases hf; rfl

/-- A prelax functor carries heterogeneously equal 2-cells to heterogeneously equal 2-cells. -/
theorem heq_map₂ (F : PrelaxFunctor C D) {a b a' b' : C} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {η : f ⟶ g} {η' : f' ⟶ g'} (ha : a = a') (hb : b = b') (hf : HEq f f') (hg : HEq g g')
    (hη : HEq η η') : HEq (F.map₂ η) (F.map₂ η') := by
  subst ha hb; cases hf; cases hg; cases hη; rfl

/-- If a prelax functor carries the `hom` of a 2-isomorphism `θ` to the `hom` of `θ'` (over equal
objects and heterogeneously equal 1-cells), it carries `θ.inv` to `θ'.inv`: inverses are unique. -/
theorem heq_map₂_inv (F : PrelaxFunctor C D) {a b : C} {f g : a ⟶ b} {a' b' : D} {f' g' : a' ⟶ b'}
    (θ : f ≅ g) (θ' : f' ≅ g') (ha : F.obj a = a') (hb : F.obj b = b') (hf : HEq (F.map f) f')
    (hg : HEq (F.map g) g') (h : HEq (F.map₂ θ.hom) θ'.hom) : HEq (F.map₂ θ.inv) θ'.inv := by
  subst ha hb; cases hf; cases hg
  have e : F.map₂Iso θ = θ' := Iso.ext (eq_of_heq h)
  exact heq_of_eq (by rw [← e]; rfl)

end HEqTools

open MonoidalBicategory BraidedMonoidalBicategory

variable (B : Type u) [Bicategory.{w, v} B] [BraidedMonoidalBicategoryWeak B]
variable (B' : Type u') [Bicategory.{w', v'} B'] [BraidedMonoidalBicategoryWeak B']

/-- A strict braided monoidal functor `E : B → B'` between braided monoidal bicategories (Gurski,
`advbmb2rev.tex` line 1312; node `def_strict_braided_monoidal_functor`): a strict functor of
bicategories (`StrictPseudofunctor`: `E(U_X) = U_{EX}`, `E(f ⊙ g) = E f ⊙ E g`, `E` preserves vertical
composition, whiskering and the associator and unitors of `B` for `⊙`) that preserves the whole braided
monoidal structure on the nose: `E(I) = I'`, `E(X ⊗ Y) = E X ⊗' E Y`, and `E` carries `⊗` on 1- and
2-cells, the tensorator `χ` and unit constraint `ι` of `⊗`, the associator `a`, `a^•`, `η^a`, `ε^a`,
their naturality 2-cells, the unitors `L`, `L^•`, `η^L`, `ε^L`, `R`, `R^•`, `η^R`, `ε^R` and their
naturality 2-cells, `π`, `λ`, `μ`, `ρ`, the braiding `b`, `b^•`, `η^b`, `ε^b`, `b_{(f,g)}`,
`(b^•)_{(f,g)}` and the hexagon modifications `R`, `S` to the corresponding cells of `B'` at the image
objects. Equalities of cells across the object equalities are heterogeneous (`HEq`), see the module
docstring. -/
structure StrictBraidedMonoidalFunctor extends StrictPseudofunctor B B' where
  /-- `E(I) = I'` (Gurski line 1297: strictly preserves the unit). -/
  map_unit : obj (unitObj B) = unitObj B'
  /-- `E(X ⊗ Y) = E X ⊗' E Y` on 0-cells. -/
  map_tensorObj (X Y : B) : obj (X ⊗ Y) = obj X ⊗ obj Y
  /-- `E(f ⊗ g) = E f ⊗' E g` on 1-cells. -/
  map_tensorHom {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') : HEq (map (f ⊗ₘ g)) (map f ⊗ₘ map g)
  /-- `E(α ⊗ β) = E α ⊗' E β` on 2-cells (`⊗` applied to the 2-cell `(α, β)` of `B × B`). -/
  map₂_tensorHom {X X' Y Y' : B} {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (α : f ⟶ f') (β : g ⟶ g') :
    HEq (map₂ ((tensorFun B).map₂ ((α ×ₘ β : (f ×ₘ g) ⟶ (f' ×ₘ g')))))
      ((tensorFun B').map₂ ((map₂ α ×ₘ map₂ β : (map f ×ₘ map g) ⟶ (map f' ×ₘ map g'))))
  /-- `E` carries the tensorator `χ_{(f,g),(f',g')} = ⊗.mapComp` to that of `⊗'` at the images. -/
  map₂_tensorator {X X' X'' Y Y' Y'' : B} (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'')
      (g' : Y' ⟶ Y'') :
    HEq (map₂ ((tensorFun B).mapComp (f ×ₘ g) (f' ×ₘ g')).hom)
      ((tensorFun B').mapComp (map f ×ₘ map g) (map f' ×ₘ map g')).hom
  /-- `E` carries the unit constraint `ι_{X,Y} = ⊗.mapId (X, Y)` to that of `⊗'`. -/
  map₂_tensorUnit (X Y : B) :
    HEq (map₂ ((tensorFun B).mapId (X, Y)).hom) ((tensorFun B').mapId (obj X, obj Y)).hom
  /-- `E(a_{X,Y,Z}) = a'_{EX,EY,EZ}`. -/
  map_assoc (X Y Z : B) : HEq (map (assoc X Y Z)) (assoc (obj X) (obj Y) (obj Z))
  /-- `E(a^•_{X,Y,Z}) = a'^•_{EX,EY,EZ}`. -/
  map_assocInv (X Y Z : B) : HEq (map (assocInv X Y Z)) (assocInv (obj X) (obj Y) (obj Z))
  /-- `E(η^a_{X,Y,Z}) = η^{a'}_{EX,EY,EZ}`. -/
  map₂_assocUnit (X Y Z : B) :
    HEq (map₂ (assocUnit X Y Z).hom) ((assocUnit (obj X) (obj Y) (obj Z)).hom)
  /-- `E(ε^a_{X,Y,Z}) = ε^{a'}_{EX,EY,EZ}`. -/
  map₂_assocCounit (X Y Z : B) :
    HEq (map₂ (assocCounit X Y Z).hom) ((assocCounit (obj X) (obj Y) (obj Z)).hom)
  /-- `E(a_{(f,g,h)}) = a'_{(Ef,Eg,Eh)}`. -/
  map₂_assocNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    HEq (map₂ (assocNat f g h).hom) ((assocNat (map f) (map g) (map h)).hom)
  /-- `E((a^•)_{(f,g,h)}) = (a'^•)_{(Ef,Eg,Eh)}` (the naturality of the adjoint inverse, data of the
  pseudonatural adjoint equivalence `a`; not in the node's explicit list). -/
  map₂_assocInvNat {X X' Y Y' Z Z' : B} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    HEq (map₂ (assocInvNat f g h).hom) ((assocInvNat (map f) (map g) (map h)).hom)
  /-- `E(L_X) = L'_{EX}`. -/
  map_lunit (X : B) : HEq (map (lunit X)) (lunit (obj X))
  /-- `E(L^•_X) = L'^•_{EX}`. -/
  map_lunitInv (X : B) : HEq (map (lunitInv X)) (lunitInv (obj X))
  /-- `E(η^L_X) = η^{L'}_{EX}`. -/
  map₂_lunitUnit (X : B) :
    HEq (map₂ (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B) X).hom)
      (Pseudofunctor.AdjEquiv.unitApp (lunitEquiv B') (obj X)).hom
  /-- `E(ε^L_X) = ε^{L'}_{EX}`. -/
  map₂_lunitCounit (X : B) :
    HEq (map₂ (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B) X).hom)
      (Pseudofunctor.AdjEquiv.counitApp (lunitEquiv B') (obj X)).hom
  /-- `E(L_f) = L'_{Ef}`. -/
  map₂_lunitNat {X X' : B} (f : X ⟶ X') : HEq (map₂ (lunitNat f).hom) ((lunitNat (map f)).hom)
  /-- `E((L^•)_f) = (L'^•)_{Ef}` (not in the node's explicit list). -/
  map₂_lunitInvNat {X X' : B} (f : X ⟶ X') :
    HEq (map₂ ((lunitEquiv B).inv.naturality f).hom)
      ((lunitEquiv B').inv.naturality (map f)).hom
  /-- `E(R_X) = R'_{EX}`. -/
  map_runit (X : B) : HEq (map (runit X)) (runit (obj X))
  /-- `E(R^•_X) = R'^•_{EX}`. -/
  map_runitInv (X : B) : HEq (map (runitInv X)) (runitInv (obj X))
  /-- `E(η^R_X) = η^{R'}_{EX}`. -/
  map₂_runitUnit (X : B) :
    HEq (map₂ (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B) X).hom)
      (Pseudofunctor.AdjEquiv.unitApp (runitEquiv B') (obj X)).hom
  /-- `E(ε^R_X) = ε^{R'}_{EX}`. -/
  map₂_runitCounit (X : B) :
    HEq (map₂ (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B) X).hom)
      (Pseudofunctor.AdjEquiv.counitApp (runitEquiv B') (obj X)).hom
  /-- `E(R_f) = R'_{Ef}`. -/
  map₂_runitNat {X X' : B} (f : X ⟶ X') : HEq (map₂ (runitNat f).hom) ((runitNat (map f)).hom)
  /-- `E((R^•)_f) = (R'^•)_{Ef}` (not in the node's explicit list). -/
  map₂_runitInvNat {X X' : B} (f : X ⟶ X') :
    HEq (map₂ ((runitEquiv B).inv.naturality f).hom)
      ((runitEquiv B').inv.naturality (map f)).hom
  /-- `E(π_{X,Y,Z,W}) = π'_{EX,EY,EZ,EW}`. -/
  map₂_pentagonator (X Y Z W : B) :
    HEq (map₂ (pentagonator X Y Z W).hom) ((pentagonator (obj X) (obj Y) (obj Z) (obj W)).hom)
  /-- `E(λ_{X,Y}) = λ'_{EX,EY}`. -/
  map₂_leftTwoUnitor (X Y : B) :
    HEq (map₂ (leftTwoUnitor X Y).hom) ((leftTwoUnitor (obj X) (obj Y)).hom)
  /-- `E(μ_{X,Y}) = μ'_{EX,EY}`. -/
  map₂_middleTwoUnitor (X Y : B) :
    HEq (map₂ (middleTwoUnitor X Y).hom) ((middleTwoUnitor (obj X) (obj Y)).hom)
  /-- `E(ρ_{X,Y}) = ρ'_{EX,EY}`. -/
  map₂_rightTwoUnitor (X Y : B) :
    HEq (map₂ (rightTwoUnitor X Y).hom) ((rightTwoUnitor (obj X) (obj Y)).hom)
  /-- `E(b_{X,Y}) = b'_{EX,EY}` (Gurski line 1312: strictly preserves the braiding). -/
  map_braid (X Y : B) : HEq (map (braid X Y)) (braid (obj X) (obj Y))
  /-- `E(b^•_{X,Y}) = b'^•_{EX,EY}`. -/
  map_braidInv (X Y : B) : HEq (map (braidInv X Y)) (braidInv (obj X) (obj Y))
  /-- `E(η^b_{X,Y}) = η^{b'}_{EX,EY}`. -/
  map₂_braidUnit (X Y : B) : HEq (map₂ (braidUnit X Y).hom) ((braidUnit (obj X) (obj Y)).hom)
  /-- `E(ε^b_{X,Y}) = ε^{b'}_{EX,EY}`. -/
  map₂_braidCounit (X Y : B) :
    HEq (map₂ (braidCounit X Y).hom) ((braidCounit (obj X) (obj Y)).hom)
  /-- `E(b_{(f,g)}) = b'_{(Ef,Eg)}`. -/
  map₂_braidNat {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    HEq (map₂ (braidNat f g).hom) ((braidNat (map f) (map g)).hom)
  /-- `E((b^•)_{(f,g)}) = (b'^•)_{(Ef,Eg)}`. -/
  map₂_braidInvNat {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    HEq (map₂ (braidInvNat f g).hom) ((braidInvNat (map f) (map g)).hom)
  /-- `E(R_{X,Y,Z}) = R'_{EX,EY,EZ}` (the hexagon modification `R`). -/
  map₂_hexagonR (X Y Z : B) : HEq (map₂ (hexR X Y Z).hom) ((hexR (obj X) (obj Y) (obj Z)).hom)
  /-- `E(S_{X,Y,Z}) = S'_{EX,EY,EZ}` (the hexagon modification `S`). -/
  map₂_hexagonS (X Y Z : B) : HEq (map₂ (hexS X Y Z).hom) ((hexS (obj X) (obj Y) (obj Z)).hom)

namespace StrictBraidedMonoidalFunctor

variable {B'}

/-- The identity of `B` is a strict braided monoidal functor (the identity of Gurski's category
`BrMonBicat_s`, line 1312): every field holds by reflexivity. -/
def id : StrictBraidedMonoidalFunctor B B where
  __ := StrictPseudofunctor.id B
  map_unit := rfl
  map_tensorObj _ _ := rfl
  map_tensorHom _ _ := HEq.rfl
  map₂_tensorHom _ _ := HEq.rfl
  map₂_tensorator _ _ _ _ := HEq.rfl
  map₂_tensorUnit _ _ := HEq.rfl
  map_assoc _ _ _ := HEq.rfl
  map_assocInv _ _ _ := HEq.rfl
  map₂_assocUnit _ _ _ := HEq.rfl
  map₂_assocCounit _ _ _ := HEq.rfl
  map₂_assocNat _ _ _ := HEq.rfl
  map₂_assocInvNat _ _ _ := HEq.rfl
  map_lunit _ := HEq.rfl
  map_lunitInv _ := HEq.rfl
  map₂_lunitUnit _ := HEq.rfl
  map₂_lunitCounit _ := HEq.rfl
  map₂_lunitNat _ := HEq.rfl
  map₂_lunitInvNat _ := HEq.rfl
  map_runit _ := HEq.rfl
  map_runitInv _ := HEq.rfl
  map₂_runitUnit _ := HEq.rfl
  map₂_runitCounit _ := HEq.rfl
  map₂_runitNat _ := HEq.rfl
  map₂_runitInvNat _ := HEq.rfl
  map₂_pentagonator _ _ _ _ := HEq.rfl
  map₂_leftTwoUnitor _ _ := HEq.rfl
  map₂_middleTwoUnitor _ _ := HEq.rfl
  map₂_rightTwoUnitor _ _ := HEq.rfl
  map_braid _ _ := HEq.rfl
  map_braidInv _ _ := HEq.rfl
  map₂_braidUnit _ _ := HEq.rfl
  map₂_braidCounit _ _ := HEq.rfl
  map₂_braidNat _ _ := HEq.rfl
  map₂_braidInvNat _ _ := HEq.rfl
  map₂_hexagonR _ _ _ := HEq.rfl
  map₂_hexagonS _ _ _ := HEq.rfl

end StrictBraidedMonoidalFunctor

end Cattrace
