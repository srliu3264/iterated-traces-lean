import Cattrace.Bicategory.Monoidal.Quasistrict

/-!
# Schommer-Pries's Lemma 2.29: the interchanger determines the tensorator and the braiding's naturality cells

DAG node `schommer_pries_lem_2_29` (`literature/schommer-pries-classification-2d-etfts/src/chap2-SymBicat.tex`, Lemma
`lma:QSbraidinggivenbyinterchange`, lines 2413-2447, PDF p. 145), read in the quasistrict classes of
`coord/changes/quasistrict.md` §3, §6 (the human's ruling of 2026-10-30 on `coord/HUMAN.md` question 1):

> In a quasistrict symmetric monoidal 2-category the coherence cells `φ^⊗_{(f,id),(id,g')}` determine the coherence cells
> `φ^⊗_{(f,f'),(g,g')}`, and together with the components `β_{a,b}` determine the coherence cells `β_{f,f'}`. In particular
> `β_{f,f'}` is an identity if either `f` or `f'` is a component of `β`.

Conventions (`def_monoidal_bicategory`, `def_braided_monoidal_bicategory`): composition diagrammatic (`f ≫ g` is "`f` then `g`"),
`X ⊗ Y`, `f ⊗ₘ g`. The tensorator is `χ_{(u,u'),(v,v')} := (tensorFun B).mapComp (u ×ₘ u') (v ×ₘ v') : (u ≫ v) ⊗ₘ (u' ≫ v') ≅
(u ⊗ₘ u') ≫ (v ⊗ₘ v')` (Schommer-Pries's `φ^⊗_{(v,v'),(u,u')}` inverted and in diagrammatic order); the interchanger is
`Σ_{f,k} := interchanger f k : (f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ k) ≅ (𝟙 X ⊗ₘ k) ≫ (f ⊗ₘ 𝟙 Y')` (`def_gray_monoid`: `Σ_{f,k} = χ⁻¹_{(f,𝟙),(𝟙,k)} ;
⊗(unitors) ; χ_{(𝟙,k),(f,𝟙)}`, whose first two factors are casts, so `χ_{(𝟙 X,k),(f,𝟙 Y')} = cast ; Σ_{f,k}`); the braiding's
naturality cell is `b_{(f,g)} := braidNat f g : (f ⊗ₘ g) ≫ b_{X',Y'} ≅ b_{X,Y} ≫ (g ⊗ₘ f)`. In the quasistrict model
`h ⊗ₘ k = (h ⊗ₘ 𝟙) ≫ (𝟙 ⊗ₘ k)` as 1-cells (`MonoidalBicategory.tensorHom_eq_comp`, "first the maps on the left"), and `B` is a
strict 2-category; the equalities of 1-cells `k₁`, `k₂`, `h₁`, `h₂` below hold by these, and `eqToIso` of them are the casts of
the formulas.

## The three claims

* (i) `MonoidalBicategory.tensor_mapComp_eq_interchanger`: `χ_{(g,g'),(f,f')} = eqToIso k₁ ≪≫ (g ⊗ₘ 𝟙 Y) ◁ (Σ_{f,g'} ▷ (𝟙 X'' ⊗ₘ f'))
  ≪≫ eqToIso k₂`, with `k₁ : (g ≫ f) ⊗ₘ (g' ≫ f') = (g ⊗ₘ 𝟙 Y) ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X'' ⊗ₘ g')) ≫ (𝟙 X'' ⊗ₘ f'))` and
  `k₂ : (g ⊗ₘ 𝟙 Y) ≫ (((𝟙 X' ⊗ₘ g') ≫ (f ⊗ₘ 𝟙 Y')) ≫ (𝟙 X'' ⊗ₘ f')) = (g ⊗ₘ g') ≫ (f ⊗ₘ f')`. In particular `χ_{(g,g'),(f,f')}`
  is a cast whenever `Σ_{f,g'}` is (`f` or `g'` an identity, a cast, or a component of `b`).
* (ii) `BraidedMonoidalBicategory.braidNat_eq_interchanger`: `b_{(f,g)} = eqToIso h₁ ≪≫ b_{X,Y} ◁ Σ_{g,f}⁻¹ ≪≫ eqToIso h₂`, with
  `h₁ : (f ⊗ₘ g) ≫ b_{X',Y'} = b_{X,Y} ≫ ((𝟙 Y ⊗ₘ f) ≫ (g ⊗ₘ 𝟙 X'))` and `h₂ : b_{X,Y} ≫ ((g ⊗ₘ 𝟙 X) ≫ (𝟙 Y' ⊗ₘ f)) = b_{X,Y} ≫ (g ⊗ₘ f)`;
  `braidNat_hom_eq_interchanger` is its `hom` form.
* (ii)' `BraidedMonoidalBicategory.braidNat_eq_interchanger_whiskerRight`: the same cell at the other factorization
  `f ×ₘ g = (𝟙 X ×ₘ g) ≫ (f ×ₘ 𝟙 Y')`, `b_{(f,g)} = eqToIso h₁' ≪≫ Σ_{f,g} ▷ b_{X',Y'} ≪≫ eqToIso h₂'`; comparing it with (ii) gives
  **(F')** `interchanger_whiskerRight_braid`, the braid slide of the interchanger itself:
  `Σ_{f,g}.hom ▷ b_{X',Y'} = eqToHom p₁ ≫ b_{X,Y} ◁ Σ_{g,f}.inv ≫ eqToHom p₂` (with `interchanger_inv_whiskerRight_braid` and the twin
  `braid_whiskerLeft_interchanger`; `p₁ = interchanger_source_comp_braid`, `p₂ = braid_comp_interchanger_target`), requested by G2's
  pair-swap hand.
* (iii) `BraidedMonoidalBicategory.isCast_braidNat_braid_fst`, `isCast_braidNat_braid_snd`: `b_{(f,g)}` is a cast when `f` or `g` is a
  component `b_{a,b}` of the braiding (by (ii) and QS.3 through `isCast_interchanger_braid_fst/snd`); the identity and cast cases
  are the field QS.2 (`isCast_braidNat_id_fst/snd`, `isCast_braidNat_eqToHom_fst/snd` of the tool module).

The proofs use four cast-calculus helpers stated here for want of a place in the frozen tool module: the composition constraint of
a pseudofunctor at propositionally equal 1-cells (`Pseudofunctor.mapComp_hom_eqToHom_left/right`), and three "chain" lemmas peeling the
casts off the equations the axioms give (`IsCast.conj_of_chain` for (ii), `isCast_chain_assoc_left/right` for the two squares of (i)):
all their 1-cells are variables, so the algebra inside them is by `subst` and `simp`, and the main proofs only instantiate them.

## Schommer-Pries's proof, in this module's terms

(i) The first square of his proof, "commutative since `⊗` is a homomorphism": the pseudofunctor axiom of `⊗` for the triple
composite `(g ×ₘ g') ≫ (f ×ₘ 𝟙 Y') ≫ (𝟙 X'' ×ₘ f')` of `B × B` (Mathlib's `Pseudofunctor.mapComp_assoc_left/right`) relates `χ` at
`((g,g'), (f ≫ 𝟙 X', 𝟙 Y' ≫ f'))` to `χ_{(g,g'),(f,𝟙 Y')}` whiskered by `𝟙 X'' ⊗ₘ f'` and to `χ_{((g,g') ≫ (f,𝟙)),(𝟙 X'',f')}`; the
latter is a cast by the cubical field `tensor_mapComp_cubical_fst` (the later map's left component an identity), and
`f ×ₘ f' = (f ×ₘ 𝟙 Y') ≫ (𝟙 X'' ×ₘ f')` in the strict 2-category `B × B`. The second square ("in a similar manner"): `χ_{(g,g'),(f,𝟙)}`
is determined by the same axiom at `(g ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ g') ≫ (f ×ₘ 𝟙 Y')` from `χ_{(𝟙 X',g'),(f,𝟙 Y')}`, the cubical cast
`tensor_mapComp_cubical_snd` and `g ⊗ₘ g' = (g ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g')`. Since `Σ_{f,g'} = χ⁻¹_{(f,𝟙),(𝟙,g')} ; ⊗(unitors) ;
χ_{(𝟙,g'),(f,𝟙)}` with its first two factors casts (`tensor_mapComp_cubical_*`, the unitors of the strict `B`),
`χ_{(𝟙 X',g'),(f,𝟙 Y')} = cast ; Σ_{f,g'}`; the casts collect into `k₁`, `k₂` (two casts between the same 1-cells are equal,
`IsCast.ext`). The node's text writes `Σ_{f,g'}⁻¹` here; with its `k₁`, `k₂` (and in the mathematics) the middle factor is
`Σ_{f,g'}` itself, as stated.

(ii) His second diagram, "since `β` is a natural transformation": the naturality cell of `b` at the composite
`f ×ₘ g = (f ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ g)` is, by the composition axiom of a pseudonatural transformation (Mathlib's
`StrongTrans.naturality_comp_hom`), the pasting of the cells at `(f, 𝟙 Y)` and `(𝟙 X', g)` with the composition constraints of the
source `⊗` and of the target `⊗ ∘ swap`: `(⊗).mapComp (f ×ₘ 𝟙) (𝟙 ×ₘ g)` is the cubical cast, the two one-sided cells are the casts
`braidNat_id_snd f`, `braidNat_id_fst g` (QS.2), the associators of `B` are casts, and `(⊗ ∘ swap).mapComp (f ×ₘ 𝟙) (𝟙 ×ₘ g) =
(⊗).map₂Iso (swap.mapComp ..) ≪≫ χ_{(𝟙 Y,f),(g,𝟙 X')}` with `swap` strict (its constraint a cast) and `χ_{(𝟙 Y,f),(g,𝟙 X')} =
cast ; Σ_{g,f}`. Hence `(braidNat f g).hom ≫ b_{X,Y} ◁ (cast ≫ Σ_{g,f}.hom) = cast`, i.e. `(braidNat f g).hom = cast ≫ b_{X,Y} ◁
Σ_{g,f}.inv ≫ cast`, the casts `eqToHom h₁`, `eqToHom h₂` with `h₁`, `h₂` from `tensorHom_eq_comp` and the QS.2 1-cell equations
`braid_natural_id_snd f`, `braid_natural_id_fst g`.

(iii) "The final statement of the lemma is also clear from this formula": for `f` or `g` a component `b_{a,b}`, `Σ_{g,f}` is a cast
by QS.3 (`isCast_interchanger_braid_fst/snd`), so by (ii) `braidNat f g` is `eqToHom h₁ ≫ b ◁ cast ≫ eqToHom h₂`, a cast by
`IsCast.comp`, `IsCast.whiskerLeft`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans Cattrace.MonoidalBicategory

namespace Cattrace

/-! ### Cast-calculus helpers (1-cells all variables; the algebra by `subst` and `simp`) -/

section Helpers

variable {B : Type u} [Bicategory.{w, v} B]

/-- The composition constraint of a pseudofunctor at a 1-cell equal to its first factor, through the casts. -/
theorem Pseudofunctor.mapComp_hom_eqToHom_left {C : Type u} [Bicategory.{w, v} C] (F : CategoryTheory.Pseudofunctor C B)
    {x y z : C} {a a' : x ⟶ y} (h : a = a') (b : y ⟶ z) :
    (F.mapComp a' b).hom = F.map₂ (eqToHom h.symm ▷ b) ≫ (F.mapComp a b).hom ≫ F.map₂ (eqToHom h) ▷ F.map b := by
  subst h; simp

/-- The composition constraint of a pseudofunctor at a 1-cell equal to its second factor, through the casts. -/
theorem Pseudofunctor.mapComp_hom_eqToHom_right {C : Type u} [Bicategory.{w, v} C] (F : CategoryTheory.Pseudofunctor C B)
    {x y z : C} (a : x ⟶ y) {b b' : y ⟶ z} (h : b = b') :
    (F.mapComp a b').hom = F.map₂ (a ◁ eqToHom h.symm) ≫ (F.mapComp a b).hom ≫ F.map a ◁ F.map₂ (eqToHom h) := by
  subst h; simp

/-- Peeling the casts off the chain `c ≫ N ≫ d₁ ≫ bb ◁ (d₂ ≫ d₃ ≫ d₄ ≫ S)` (the shape of `StrongTrans.naturality_comp` after the
constraints are unfolded): if the chain, `c` and `d₁ ≫ bb ◁ (d₂ ≫ d₃ ≫ d₄)` are casts, then `N ≫ e ≫ bb ◁ S` is a cast for every
cast `e` between the same 1-cells as `d₁ ≫ bb ◁ (d₂ ≫ d₃ ≫ d₄)`. -/
theorem IsCast.conj_of_chain {a m b : B} {x y z : a ⟶ b} (bb : a ⟶ m) {q₁ q₂ q₃ q₄ q₅ : m ⟶ b} {c : x ⟶ y} {N : y ⟶ z}
    {d₁ : z ⟶ bb ≫ q₁} {d₂ : q₁ ⟶ q₂} {d₃ : q₂ ⟶ q₃} {d₄ : q₃ ⟶ q₄} {S : q₄ ⟶ q₅} {e : z ⟶ bb ≫ q₄} (hc : IsCast c)
    (hd : IsCast (d₁ ≫ bb ◁ (d₂ ≫ d₃ ≫ d₄))) (he : IsCast e) (h : IsCast (c ≫ N ≫ d₁ ≫ bb ◁ (d₂ ≫ d₃ ≫ d₄ ≫ S))) :
    IsCast (N ≫ e ≫ bb ◁ S) := by
  obtain ⟨p, rfl⟩ := hc; subst p
  rw [IsCast.ext he hd]
  simpa [Bicategory.whiskerLeft_comp] using h

/-- The chain of the pseudofunctor axiom `mapComp_assoc_left` with all factors but `N` and the isomorphism `S` casts: then
`N ≫ e ≫ bb ◁ S.inv` is a cast for every cast `e` (the first square of (i)). -/
theorem isCast_chain_assoc_left {a m b : B} (bb : a ⟶ m) {x y z x₁ w₁ w₂ : a ⟶ b} {q₀ q₁ q₂ q₃ : m ⟶ b} {L : x ⟶ y} {N : y ⟶ z}
    {R : z ⟶ w₁} {D : w₁ ⟶ w₂} {c₄ : x ⟶ x₁} {c₅ : x₁ ⟶ bb ≫ q₀} {d₁ : q₀ ⟶ q₁} {d₂ : q₁ ⟶ q₂} (S : q₂ ≅ q₃) {c₈ : bb ≫ q₃ ⟶ w₂}
    {e : z ⟶ bb ≫ q₃} (hL : IsCast L) (hR : IsCast R) (hD : IsCast D) (hc₄ : IsCast c₄) (hc₅ : IsCast c₅) (hd₁ : IsCast d₁)
    (hd₂ : IsCast d₂) (hc₈ : IsCast c₈) (he : IsCast e) (h : (L ≫ N ≫ R) ≫ D = c₄ ≫ c₅ ≫ bb ◁ (d₁ ≫ d₂ ≫ S.hom) ≫ c₈) :
    IsCast (N ≫ e ≫ bb ◁ S.inv) := by
  obtain ⟨pe, rfl⟩ := he; subst pe
  obtain ⟨pR, rfl⟩ := hR; subst pR
  obtain ⟨pD, rfl⟩ := hD; subst pD
  obtain ⟨pL, rfl⟩ := hL; subst pL
  obtain ⟨p₄, rfl⟩ := hc₄; subst p₄
  obtain ⟨p₅, rfl⟩ := hc₅; subst p₅
  obtain ⟨p₁, rfl⟩ := hd₁; subst p₁
  obtain ⟨p₂, rfl⟩ := hd₂; subst p₂
  obtain ⟨p₈, rfl⟩ := hc₈
  simp at h
  rw [h]
  exact ⟨rfl, by simp⟩

/-- The chain of `StrongTrans.naturality_comp` read on the source side (the factorization `(𝟙 ×ₘ g) ≫ (f ×ₘ 𝟙)`): all factors but
`N` and the isomorphism `S` (whiskered on the right by `b'`) casts, then `N ≫ e ≫ S.inv ▷ b'` is a cast for every cast `e`. -/
theorem isCast_chain_whiskerRight {a₀ a₁ a₂ a₃ : B} (bb : a₀ ⟶ a₁) (b' : a₃ ⟶ a₂) {q q' t₀ t₁ : a₀ ⟶ a₃} (S : q ≅ q')
    {y : a₀ ⟶ a₂} {p₀ p₁ p₂ p₃ : a₁ ⟶ a₂} {w₁ w₂ w₃ w₄ : a₀ ⟶ a₂} {c₁ : t₀ ≫ b' ⟶ y} {N : y ⟶ bb ≫ p₀} {c₂ : p₀ ⟶ p₁}
    {c₄ : p₁ ⟶ p₂} {c₅ : p₂ ⟶ p₃} {m : t₀ ⟶ t₁} {a : t₁ ⟶ q} {r₁ : q' ≫ b' ⟶ w₁} {r₂ : w₁ ⟶ w₂} {r₃ : w₂ ⟶ w₃} {r₄ : w₃ ⟶ w₄}
    {r₅ : w₄ ⟶ bb ≫ p₃} {e : bb ≫ p₀ ⟶ q' ≫ b'} (hc₁ : IsCast c₁) (hc₂ : IsCast c₂) (hc₄ : IsCast c₄) (hc₅ : IsCast c₅)
    (hm : IsCast m) (ha : IsCast a) (hr₁ : IsCast r₁) (hr₂ : IsCast r₂) (hr₃ : IsCast r₃) (hr₄ : IsCast r₄) (hr₅ : IsCast r₅)
    (he : IsCast e) (h : (c₁ ≫ N ≫ bb ◁ c₂) ≫ bb ◁ (c₄ ≫ c₅) = (m ≫ a ≫ S.hom) ▷ b' ≫ r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ r₅) :
    IsCast (N ≫ e ≫ S.inv ▷ b') := by
  obtain ⟨p, rfl⟩ := hc₁; subst p
  obtain ⟨p, rfl⟩ := hc₂; subst p
  obtain ⟨p, rfl⟩ := hc₄; subst p
  obtain ⟨p, rfl⟩ := hc₅; subst p
  obtain ⟨p, rfl⟩ := hm; subst p
  obtain ⟨p, rfl⟩ := ha; subst p
  obtain ⟨p, rfl⟩ := hr₁; subst p
  obtain ⟨p, rfl⟩ := hr₂; subst p
  obtain ⟨p, rfl⟩ := hr₃; subst p
  obtain ⟨p, rfl⟩ := hr₄; subst p
  obtain ⟨p₅, rfl⟩ := hr₅
  obtain ⟨pe, rfl⟩ := he
  simp at h
  rw [h]
  exact ⟨rfl, by simp⟩

variable [Bicategory.Strict B]

/-- The chain of the pseudofunctor axiom `mapComp_assoc_right`, in a strict 2-category, with the first square's result
`N₂ ≫ e₂ ≫ bb ◁ S.inv` a cast: then `N ≫ e ≫ bb ◁ (S.inv ▷ ww)` is a cast (the second square of (i)). -/
theorem isCast_chain_assoc_right {a m k a₁ b : B} (bb : a ⟶ m) {q₂ q₃ : m ⟶ k} (S : q₂ ≅ q₃) (ww : k ⟶ b) (uu : a ⟶ a₁)
    {vw vv' : a₁ ⟶ b} {vv : a₁ ⟶ k} {x y x₁ : a ⟶ b} {t : a ⟶ k} {L' : x ⟶ y} {N : y ⟶ uu ≫ vv'} {R' : uu ≫ vv' ⟶ uu ≫ vw}
    {Dw : vw ⟶ vv ≫ ww} {c₁' : x ⟶ x₁} {E' : x₁ ⟶ t ≫ ww} {N₂ : t ⟶ uu ≫ vv} {e₂ : uu ≫ vv ⟶ bb ≫ q₃}
    {e : uu ≫ vv' ⟶ bb ≫ (q₃ ≫ ww)} (hL' : IsCast L') (hR' : IsCast R') (hDw : IsCast Dw) (hc₁' : IsCast c₁')
    (hE' : IsCast E') (he₂ : IsCast e₂) (he : IsCast e) (hN₂ : IsCast (N₂ ≫ e₂ ≫ bb ◁ S.inv))
    (h : (L' ≫ N ≫ R') ≫ uu ◁ Dw = c₁' ≫ E' ≫ N₂ ▷ ww ≫ (α_ uu vv ww).hom) : IsCast (N ≫ e ≫ bb ◁ (S.inv ▷ ww)) := by
  obtain ⟨pL, rfl⟩ := hL'; subst pL
  obtain ⟨pc, rfl⟩ := hc₁'; subst pc
  obtain ⟨pE, rfl⟩ := hE'; subst pE
  obtain ⟨pD, rfl⟩ := hDw; subst pD
  obtain ⟨pR, rfl⟩ := hR'
  obtain ⟨pe₂, rfl⟩ := he₂
  obtain ⟨pe, rfl⟩ := he
  obtain ⟨pK, hK⟩ := hN₂
  have hN₂' : N₂ = eqToHom pK ≫ bb ◁ S.hom ≫ eqToHom pe₂.symm := by
    rw [← hK]; simp
  have hN' : N = N₂ ▷ ww ≫ (α_ uu vv ww).hom ≫ eqToHom pR.symm := by
    simp at h
    rw [← Category.assoc, ← h]; simp
  have hα : eqToHom pe₂.symm ▷ ww ≫ (α_ uu vv ww).hom ≫ eqToHom pR.symm ≫ eqToHom pe = (α_ bb q₃ ww).hom :=
    IsCast.ext (IsCast.comp (IsCast.whiskerRight (IsCast.eqToHom _) _) (IsCast.comp (IsCastIso.associator _ _ _)
      (IsCast.comp (IsCast.eqToHom _) (IsCast.eqToHom _)))) (IsCastIso.associator _ _ _)
  have hα' := reassoc_of% hα
  rw [hN', hN₂']
  simp only [comp_whiskerRight, Category.assoc]
  rw [hα', Bicategory.whisker_assoc_assoc, Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_hom_inv_whiskerRight, Category.comp_id]
  exact IsCast.comp (IsCast.whiskerRight (IsCast.eqToHom _) _) (IsCastIso.associator _ _ _)

end Helpers

/-! ### (i) The tensorator is the interchanger, whiskered and conjugated by casts -/

section Tensorator

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

open MonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace MonoidalBicategory

/-- `k₁`: the tensor of two composites, split into its four one-sided letters, left maps first (the cubical equations
`tensorHom_eq_comp`, `tensorHom_id_comp_tensorHom`, `tensorHom_comp_id_tensorHom` in the strict 2-category `B`). -/
theorem comp_tensorHom_comp_split {X X' X'' Y Y' Y'' : B} (g : X ⟶ X') (g' : Y ⟶ Y') (f : X' ⟶ X'') (f' : Y' ⟶ Y'') :
    (g ≫ f) ⊗ₘ (g' ≫ f') = (g ⊗ₘ 𝟙 Y) ≫ (((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X'' ⊗ₘ g')) ≫ (𝟙 X'' ⊗ₘ f')) := by
  rw [tensorHom_eq_comp (g ≫ f) (g' ≫ f'), ← tensorHom_id_comp_tensorHom g f (𝟙 Y), ← tensorHom_comp_id_tensorHom (𝟙 X'') g' f']
  simp only [Category.assoc]

/-- `k₂`: the composite of two tensors, each split into its two one-sided letters (`tensorHom_eq_comp`). -/
theorem tensorHom_comp_tensorHom_split {X X' X'' Y Y' Y'' : B} (g : X ⟶ X') (g' : Y ⟶ Y') (f : X' ⟶ X'') (f' : Y' ⟶ Y'') :
    (g ⊗ₘ 𝟙 Y) ≫ (((𝟙 X' ⊗ₘ g') ≫ (f ⊗ₘ 𝟙 Y')) ≫ (𝟙 X'' ⊗ₘ f')) = (g ⊗ₘ g') ≫ (f ⊗ₘ f') := by
  rw [tensorHom_eq_comp g g', tensorHom_eq_comp f f']
  simp only [Category.assoc]

/-- The first square's cast: `(g ⊗ g') ≫ (f ⊗ U) = (g ⊗ U) ≫ ((U ⊗ g') ≫ (f ⊗ U))` (`tensorHom_eq_comp`). -/
theorem tensorHom_comp_tensorHom_id_split {X X' X'' Y Y' : B} (g : X ⟶ X') (g' : Y ⟶ Y') (f : X' ⟶ X'') :
    (g ⊗ₘ g') ≫ (f ⊗ₘ 𝟙 Y') = (g ⊗ₘ 𝟙 Y) ≫ ((𝟙 X' ⊗ₘ g') ≫ (f ⊗ₘ 𝟙 Y')) := by
  rw [tensorHom_eq_comp g g', Category.assoc]

/-- **(i)** (Schommer-Pries, Lemma 2.29, first part) The tensorator `χ_{(g,g'),(f,f')} = (tensorFun B).mapComp (g ×ₘ g') (f ×ₘ f')`
is the interchanger `Σ_{f,g'}` whiskered by `g ⊗ₘ 𝟙 Y` on the left and `𝟙 X'' ⊗ₘ f'` on the right, conjugated by the casts `k₁`, `k₂`.
Proof (his first square, "since `⊗` is a homomorphism"): the pseudofunctor axiom of `⊗` (`Pseudofunctor.mapComp_assoc_left_hom`) at
`(g ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ g') ≫ (f ×ₘ 𝟙 Y')` gives `χ_{(g,g'),(f,𝟙 Y')}` as a cast-conjugate of `(g ⊗ₘ 𝟙 Y) ◁ χ_{(𝟙 X',g'),(f,𝟙 Y')}`, i.e. of
`(g ⊗ₘ 𝟙 Y) ◁ Σ_{f,g'}` (the definition of `interchanger`, its first two factors casts; `isCast_chain_assoc_left`); then
`Pseudofunctor.mapComp_assoc_right_hom` at `(g ×ₘ g') ≫ (f ×ₘ 𝟙 Y') ≫ (𝟙 X'' ×ₘ f')` gives `χ_{(g,g'),(f,f')}` as a cast-conjugate of
`χ_{(g,g'),(f,𝟙 Y')} ▷ (𝟙 X'' ⊗ₘ f')` (`isCast_chain_assoc_right`); the cubical casts are `tensor_mapComp_cubical_fst/snd`, the equalities
`f ×ₘ f' = (f ×ₘ 𝟙) ≫ (𝟙 ×ₘ f')`, `g ×ₘ g' = (g ×ₘ 𝟙) ≫ (𝟙 ×ₘ g')` of `B × B` enter through `mapComp_hom_eqToHom_left/right`, and the
collected casts are `eqToHom k₁`, `eqToHom k₂` (`IsCast.eq_of`). -/
theorem tensor_mapComp_eq_interchanger {X X' X'' Y Y' Y'' : B} (g : X ⟶ X') (g' : Y ⟶ Y') (f : X' ⟶ X'') (f' : Y' ⟶ Y'') :
    (tensorFun B).mapComp (g ×ₘ g') (f ×ₘ f') =
      eqToIso (comp_tensorHom_comp_split g g' f f') ≪≫
        whiskerLeftIso (g ⊗ₘ 𝟙 Y) (whiskerRightIso (interchanger f g') (𝟙 X'' ⊗ₘ f')) ≪≫
        eqToIso (tensorHom_comp_tensorHom_split g g' f f') := by
  have e₁ : (g ×ₘ g' : (X, Y) ⟶ (X', Y')) = (g ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ g') :=
    Prod.hom_ext (Category.comp_id g).symm (Category.id_comp g').symm
  have e₂ : (f ×ₘ f' : (X', Y') ⟶ (X'', Y'')) = (f ×ₘ 𝟙 Y') ≫ (𝟙 X'' ×ₘ f') :=
    Prod.hom_ext (Category.comp_id f).symm (Category.id_comp f').symm
  -- the interchanger's last factor is `χ_{(𝟙 X',g'),(f,𝟙 Y')}`
  have hSig : (interchanger f g').hom = ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X'' ×ₘ g')).inv ≫
      ((tensorFun B).map₂Iso (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ g' ≪≫ (ρ_ g').symm))).hom ≫
        ((tensorFun B).mapComp (𝟙 X' ×ₘ g') (f ×ₘ 𝟙 Y')).hom := rfl
  have hC : ((tensorFun B).mapComp (𝟙 X' ×ₘ g') (f ×ₘ 𝟙 Y')).hom =
      ((tensorFun B).map₂Iso (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ g' ≪≫ (ρ_ g').symm))).inv ≫
        ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X'' ×ₘ g')).hom ≫ (interchanger f g').hom := by
    rw [hSig, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  -- the first square: `χ_{(g,g'),(f,𝟙)}` from `χ_{(𝟙,g'),(f,𝟙)}`
  have h2 := (tensorFun B).mapComp_assoc_left_hom (g ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g') (f ×ₘ 𝟙 Y')
  rw [Pseudofunctor.mapComp_hom_eqToHom_left (tensorFun B) e₁ (f ×ₘ 𝟙 Y'), hC] at h2
  have hS1 : IsCast (((tensorFun B).mapComp (g ×ₘ g') (f ×ₘ 𝟙 Y')).hom ≫
      eqToHom (tensorHom_comp_tensorHom_id_split g g' f) ≫ (g ⊗ₘ 𝟙 Y) ◁ (interchanger f g').inv) :=
    isCast_chain_assoc_left (g ⊗ₘ 𝟙 Y) (interchanger f g')
      (IsCast.map₂ _ (IsCast.whiskerRight (IsCast.eqToHom _) _)) (IsCast.whiskerRight (IsCast.map₂ _ (IsCast.eqToHom _)) _)
      (IsCast.whiskerRight (IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_snd g (𝟙 X') g')) _)
      (IsCast.map₂ _ (IsCastIso.associator _ _ _))
      (IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_snd g (𝟙 X' ≫ f) (g' ≫ 𝟙 Y')))
      (IsCastIso.tensor_map₂_prod ((IsCastIso.rightUnitor f).trans (IsCastIso.leftUnitor f).symm)
        ((IsCastIso.leftUnitor g').trans (IsCastIso.rightUnitor g').symm)).inv
      (IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_snd f (𝟙 X'') g')) (IsCastIso.associator _ _ _).inv
      (IsCast.eqToHom _) h2
  -- the second square: `χ_{(g,g'),(f,f')}` from `χ_{(g,g'),(f,𝟙)}`
  have h1 := (tensorFun B).mapComp_assoc_right_hom (g ×ₘ g') (f ×ₘ 𝟙 Y') (𝟙 X'' ×ₘ f')
  rw [Pseudofunctor.mapComp_hom_eqToHom_right (tensorFun B) (g ×ₘ g') e₂] at h1
  have key : ((tensorFun B).mapComp (g ×ₘ g') (f ×ₘ f')).hom ≫ eqToHom (tensorHom_comp_tensorHom_split g g' f f').symm ≫
      (g ⊗ₘ 𝟙 Y) ◁ ((interchanger f g').inv ▷ (𝟙 X'' ⊗ₘ f')) = eqToHom (comp_tensorHom_comp_split g g' f f') :=
    IsCast.eq_of (isCast_chain_assoc_right (g ⊗ₘ 𝟙 Y) (interchanger f g') (𝟙 X'' ⊗ₘ f') (g ⊗ₘ g')
      (IsCast.map₂ _ (IsCast.whiskerLeft _ (IsCast.eqToHom _))) (IsCast.whiskerLeft _ (IsCast.map₂ _ (IsCast.eqToHom _)))
      (IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_snd f (𝟙 X'') f'))
      (IsCast.map₂ _ (IsCastIso.associator _ _ _).inv)
      (IsCastIso.ofEq _ (MonoidalBicategory.tensor_mapComp_cubical_fst (g ≫ f) (g' ≫ 𝟙 Y') f')) (IsCast.eqToHom _)
      (IsCast.eqToHom _) hS1 h1) _
  ext
  simp only [Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [← key]
  simp

end MonoidalBicategory

end Tensorator

/-! ### (ii), (iii) The braiding's two-argument naturality cell is the inverse interchanger under the braiding -/

section Braiding

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryHexStruct B]

open MonoidalBicategory BraidedMonoidalBicategory

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

namespace BraidedMonoidalBicategory

/-- `h₁`: `(f ⊗ g) ≫ b_{X',Y'} = b_{X,Y} ≫ ((𝟙 Y ⊗ f) ≫ (g ⊗ 𝟙 X'))` — first the maps on the left (`tensorHom_eq_comp`), then the
two QS.2 equations `braid_natural_id_fst g`, `braid_natural_id_snd f`. -/
theorem tensorHom_comp_braid_split {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ braid X' Y' = braid X Y ≫ ((𝟙 Y ⊗ₘ f) ≫ (g ⊗ₘ 𝟙 X')) := by
  rw [tensorHom_eq_comp f g]
  simp only [Category.assoc]
  rw [braid_natural_id_fst g]
  conv_lhs => rw [← Category.assoc, braid_natural_id_snd f, Category.assoc]

/-- `h₂`: `b_{X,Y} ≫ ((g ⊗ 𝟙 X) ≫ (𝟙 Y' ⊗ f)) = b_{X,Y} ≫ (g ⊗ f)` (`tensorHom_eq_comp`). -/
theorem braid_comp_split_tensorHom {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    braid X Y ≫ ((g ⊗ₘ 𝟙 X) ≫ (𝟙 Y' ⊗ₘ f)) = braid X Y ≫ (g ⊗ₘ f) := by
  rw [tensorHom_eq_comp g f]

/-- **(ii)** (Schommer-Pries, Lemma 2.29, second part) The two-argument naturality cell `b_{(f,g)} = braidNat f g` of the braiding is
the inverse interchanger `Σ_{g,f}⁻¹` whiskered by `b_{X,Y}`, conjugated by the casts `h₁`, `h₂`. Proof (his second diagram, "since `β`
is a natural transformation"): `StrongTrans.naturality_comp` of the braiding at `(f ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ g)`, which is `f ×ₘ g`
(`naturality_naturality_hom` at the cast between them); the constraint of the source `⊗` is the cubical cast
`tensor_mapComp_cubical_snd`, the one-sided cells are the QS.2 casts `braidNat_id_snd f`, `braidNat_id_fst g`, the associators of `B` are
casts, and the constraint of the target `⊗ ∘ swap` is `⊗` of the strict `swap`'s cast followed by `χ_{(𝟙 Y,f),(g,𝟙 X')} = cast ; Σ_{g,f}`
(the definition of `interchanger`); so `(braidNat f g).hom ≫ cast ≫ b ◁ Σ_{g,f}.hom` is a cast (`IsCast.conj_of_chain`), equal to
`eqToHom h₁` (`IsCast.eq_of`), which is the formula. -/
theorem braidNat_eq_interchanger {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    braidNat f g =
      eqToIso (tensorHom_comp_braid_split f g) ≪≫ whiskerLeftIso (braid X Y) (interchanger g f).symm ≪≫
        eqToIso (braid_comp_split_tensorHom f g) := by
  have e : (f ×ₘ g : (X, Y) ⟶ (X', Y')) = (f ×ₘ 𝟙 Y) ≫ (𝟙 X' ×ₘ g) :=
    Prod.hom_ext (Category.comp_id f).symm (Category.id_comp g).symm
  have hnat := (braidEquiv B).hom.naturality_naturality_hom (eqToIso e)
  have hcomp := (braidEquiv B).hom.naturality_comp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)
  -- the interchanger's last factor is `χ_{(𝟙 Y,f),(g,𝟙 X')}`, the target constraint's second factor
  have hSig : (interchanger g f).hom = ((tensorFun B).mapComp (g ×ₘ 𝟙 X) (𝟙 Y' ×ₘ f)).inv ≫
      ((tensorFun B).map₂Iso (Iso.prod (ρ_ g ≪≫ (λ_ g).symm) (λ_ f ≪≫ (ρ_ f).symm))).hom ≫
        ((tensorFun B).mapComp (𝟙 Y ×ₘ f) (g ×ₘ 𝟙 X')).hom := rfl
  have hC : ((tensorFun B).mapComp (𝟙 Y ×ₘ f) (g ×ₘ 𝟙 X')).hom =
      ((tensorFun B).map₂Iso (Iso.prod (ρ_ g ≪≫ (λ_ g).symm) (λ_ f ≪≫ (ρ_ f).symm))).inv ≫
        ((tensorFun B).mapComp (g ×ₘ 𝟙 X) (𝟙 Y' ×ₘ f)).hom ≫ (interchanger g f).hom := by
    rw [hSig, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  have hG : ((braidTarget B (tensorFun B)).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)).hom =
      ((tensorFun B).map₂Iso ((Bicategory.Prod.swap B B).toPseudofunctor.mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g))).hom ≫
        ((tensorFun B).mapComp (𝟙 Y ×ₘ f) (g ×ₘ 𝟙 X')).hom := rfl
  rw [hnat, hG, hC] at hcomp
  -- the right-hand side of the composition axiom is a cast (cubical, QS.2, associators)
  have hRHS : IsCast (((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)).hom ▷ (braidEquiv B).hom.app (X', Y') ≫
      (α_ ((tensorFun B).map (f ×ₘ 𝟙 Y)) ((tensorFun B).map (𝟙 X' ×ₘ g)) ((braidEquiv B).hom.app (X', Y'))).hom ≫
      (tensorFun B).map (f ×ₘ 𝟙 Y) ◁ ((braidEquiv B).hom.naturality (𝟙 X' ×ₘ g)).hom ≫
      (α_ ((tensorFun B).map (f ×ₘ 𝟙 Y)) ((braidEquiv B).hom.app (X', Y))
        ((braidTarget B (tensorFun B)).map (𝟙 X' ×ₘ g))).inv ≫
      ((braidEquiv B).hom.naturality (f ×ₘ 𝟙 Y)).hom ▷ (braidTarget B (tensorFun B)).map (𝟙 X' ×ₘ g) ≫
      (α_ ((braidEquiv B).hom.app (X, Y)) ((braidTarget B (tensorFun B)).map (f ×ₘ 𝟙 Y))
        ((braidTarget B (tensorFun B)).map (𝟙 X' ×ₘ g))).hom) :=
    IsCast.comp (IsCast.whiskerRight (isCast_tensor_mapComp_cubical_snd f (𝟙 X') g) _)
      (IsCast.comp (IsCastIso.associator _ _ _) (IsCast.comp (IsCast.whiskerLeft _ (isCast_braidNat_id_fst g))
        (IsCast.comp (IsCastIso.associator _ _ _).inv (IsCast.comp (IsCast.whiskerRight (isCast_braidNat_id_snd f) _)
          (IsCastIso.associator _ _ _)))))
  rw [← hcomp] at hRHS
  simp only [Category.assoc] at hRHS
  -- the casts between `braidNat f g` and `b ◁ Σ_{g,f}.hom`
  have hd : IsCast (braid X Y ◁ (braidTarget B (tensorFun B)).map₂ (eqToHom e) ≫
      braid X Y ◁ (((tensorFun B).map₂Iso ((Bicategory.Prod.swap B B).toPseudofunctor.mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g))).hom ≫
        ((tensorFun B).map₂Iso (Iso.prod (ρ_ g ≪≫ (λ_ g).symm) (λ_ f ≪≫ (ρ_ f).symm))).inv ≫
        ((tensorFun B).mapComp (g ×ₘ 𝟙 X) (𝟙 Y' ×ₘ f)).hom)) :=
    IsCast.comp (IsCast.whiskerLeft _ (IsCast.map₂ _ (IsCast.eqToHom e)))
      (IsCast.whiskerLeft _ (IsCast.comp (IsCastIso.map₂Iso _ (IsCastIso.ofEq _ (StrictPseudofunctor.mapComp_eq_eqToIso _ _ _)))
        (IsCast.comp (IsCastIso.tensor_map₂_prod ((IsCastIso.rightUnitor g).trans (IsCastIso.leftUnitor g).symm)
          ((IsCastIso.leftUnitor f).trans (IsCastIso.rightUnitor f).symm)).inv
          (isCast_tensor_mapComp_cubical_snd g (𝟙 Y') f))))
  have key : (braidNat f g).hom ≫ eqToHom (braid_comp_split_tensorHom f g).symm ≫ braid X Y ◁ (interchanger g f).hom =
      eqToHom (tensorHom_comp_braid_split f g) :=
    IsCast.eq_of (IsCast.conj_of_chain (braid X Y)
      (IsCast.whiskerRight (IsCast.map₂ (tensorFun B) (IsCast.eqToHom e.symm)) (braid X' Y')) hd (IsCast.eqToHom _) hRHS) _
  ext
  simp only [Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom, Iso.symm_hom]
  rw [← key]
  simp

/-- (ii) in `hom` form: `(braidNat f g).hom = eqToHom h₁ ≫ b_{X,Y} ◁ (interchanger g f).inv ≫ eqToHom h₂`. -/
theorem braidNat_hom_eq_interchanger {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (braidNat f g).hom =
      eqToHom (tensorHom_comp_braid_split f g) ≫ braid X Y ◁ (interchanger g f).inv ≫
        eqToHom (braid_comp_split_tensorHom f g) := by
  rw [braidNat_eq_interchanger]; rfl

/-- **(iii)** (Schommer-Pries, Lemma 2.29, "in particular") `b_{(b_{a,b},g)}` is a cast: by (ii), and `Σ_{g,b_{a,b}}` is a cast by
QS.3 (`isCast_interchanger_braid_snd`). -/
theorem isCast_braidNat_braid_fst {Y Y' a b : B} (g : Y ⟶ Y') : IsCastIso (braidNat (braid a b) g) := by
  rw [braidNat_eq_interchanger]
  exact (IsCastIso.eqToIso _).trans ((IsCastIso.whiskerLeftIso _ (isCast_interchanger_braid_snd g).symm).trans
    (IsCastIso.eqToIso _))

/-- **(iii)** `b_{(f,b_{a,b})}` is a cast: by (ii), and `Σ_{b_{a,b},f}` is a cast by QS.3 (`isCast_interchanger_braid_fst`). -/
theorem isCast_braidNat_braid_snd {X X' a b : B} (f : X ⟶ X') : IsCastIso (braidNat f (braid a b)) := by
  rw [braidNat_eq_interchanger]
  exact (IsCastIso.eqToIso _).trans ((IsCastIso.whiskerLeftIso _ (isCast_interchanger_braid_fst f).symm).trans
    (IsCastIso.eqToIso _))

/-! #### (ii) at the other factorization, and the braid slide of the interchanger (F') -/

/-- `h₁'`: `(f ⊗ g) ≫ b_{X',Y'} = ((f ⊗ 𝟙 Y) ≫ (𝟙 X' ⊗ g)) ≫ b_{X',Y'}` (`tensorHom_eq_comp`). -/
theorem tensorHom_comp_braid_split' {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ braid X' Y' = ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)) ≫ braid X' Y' := by
  rw [tensorHom_eq_comp f g]

/-- `h₂'`: `((𝟙 X ⊗ g) ≫ (f ⊗ 𝟙 Y')) ≫ b_{X',Y'} = b_{X,Y} ≫ (g ⊗ f)` (the two QS.2 equations, then `tensorHom_eq_comp`). -/
theorem split_comp_braid_eq_braid_comp_tensorHom {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y')) ≫ braid X' Y' = braid X Y ≫ (g ⊗ₘ f) := by
  conv_lhs => rw [Category.assoc, braid_natural_id_snd f, ← Category.assoc, braid_natural_id_fst g, Category.assoc]
  rw [tensorHom_eq_comp g f]

/-- **(ii) at the other factorization** `f ×ₘ g = (𝟙 X ×ₘ g) ≫ (f ×ₘ 𝟙 Y')`: `b_{(f,g)}` is the interchanger `Σ_{f,g}` whiskered on
the right by `b_{X',Y'}`, conjugated by the casts `h₁'`, `h₂'`. Proof: `StrongTrans.naturality_comp` there; now the constraint of the
source `⊗` is `χ_{(𝟙 X,g),(f,𝟙 Y')} = cast ; Σ_{f,g}` (the definition of `interchanger`) and the constraint of the target `⊗ ∘ swap` is
the cubical cast `χ_{(g,𝟙 X),(𝟙 Y',f)}` after the strict `swap`'s cast; the one-sided cells are the QS.2 casts
(`isCast_chain_whiskerRight`, `IsCast.eq_of`). -/
theorem braidNat_eq_interchanger_whiskerRight {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    braidNat f g =
      eqToIso (tensorHom_comp_braid_split' f g) ≪≫ whiskerRightIso (interchanger f g) (braid X' Y') ≪≫
        eqToIso (split_comp_braid_eq_braid_comp_tensorHom f g) := by
  have e : (f ×ₘ g : (X, Y) ⟶ (X', Y')) = (𝟙 X ×ₘ g) ≫ (f ×ₘ 𝟙 Y') :=
    Prod.hom_ext (Category.id_comp f).symm (Category.comp_id g).symm
  have hnat := (braidEquiv B).hom.naturality_naturality_hom (eqToIso e)
  have hcomp := (braidEquiv B).hom.naturality_comp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')
  have hSig : (interchanger f g).hom = ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)).inv ≫
      ((tensorFun B).map₂Iso (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ g ≪≫ (ρ_ g).symm))).hom ≫
        ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')).hom := rfl
  have hC : ((tensorFun B).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')).hom =
      ((tensorFun B).map₂Iso (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ g ≪≫ (ρ_ g).symm))).inv ≫
        ((tensorFun B).mapComp (f ×ₘ 𝟙 Y) (𝟙 X' ×ₘ g)).hom ≫ (interchanger f g).hom := by
    rw [hSig, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  have hG : ((braidTarget B (tensorFun B)).mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y')).hom =
      ((tensorFun B).map₂Iso ((Bicategory.Prod.swap B B).toPseudofunctor.mapComp (𝟙 X ×ₘ g) (f ×ₘ 𝟙 Y'))).hom ≫
        ((tensorFun B).mapComp (g ×ₘ 𝟙 X) (𝟙 Y' ×ₘ f)).hom := rfl
  rw [hnat, hG, hC] at hcomp
  have key : (braidNat f g).hom ≫ eqToHom (split_comp_braid_eq_braid_comp_tensorHom f g).symm ≫
      (interchanger f g).inv ▷ braid X' Y' = eqToHom (tensorHom_comp_braid_split' f g) := by
    refine IsCast.eq_of (isCast_chain_whiskerRight (braid X Y) (braid X' Y') (interchanger f g)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcomp) _
    · exact IsCast.whiskerRight (IsCast.map₂ (tensorFun B) (IsCast.eqToHom e.symm)) (braid X' Y')
    · exact IsCast.map₂ (braidTarget B (tensorFun B)) (IsCast.eqToHom e)
    · exact IsCastIso.map₂Iso _ (IsCastIso.ofEq _ (StrictPseudofunctor.mapComp_eq_eqToIso _ _ _))
    · exact isCast_tensor_mapComp_cubical_snd g (𝟙 Y') f
    · exact (IsCastIso.tensor_map₂_prod ((IsCastIso.rightUnitor f).trans (IsCastIso.leftUnitor f).symm)
        ((IsCastIso.leftUnitor g).trans (IsCastIso.rightUnitor g).symm)).inv
    · exact isCast_tensor_mapComp_cubical_snd f (𝟙 X') g
    · exact IsCastIso.associator _ _ _
    · exact IsCast.whiskerLeft _ (isCast_braidNat_id_snd f)
    · exact (IsCastIso.associator _ _ _).inv
    · exact IsCast.whiskerRight (isCast_braidNat_id_fst g) _
    · exact IsCastIso.associator _ _ _
    · exact IsCast.eqToHom _
  ext
  simp only [Iso.trans_hom, eqToIso.hom, whiskerRightIso_hom]
  rw [← key]
  simp

/-- `p₁`: the source of `Σ_{f,g}` then `b_{X',Y'}` is `b_{X,Y}` then the source of `Σ_{g,f}⁻¹` (`h₁'⁻¹ ; h₁`). -/
theorem interchanger_source_comp_braid {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((f ⊗ₘ 𝟙 Y) ≫ (𝟙 X' ⊗ₘ g)) ≫ braid X' Y' = braid X Y ≫ ((𝟙 Y ⊗ₘ f) ≫ (g ⊗ₘ 𝟙 X')) :=
  (tensorHom_comp_braid_split' f g).symm.trans (tensorHom_comp_braid_split f g)

/-- `p₂`: `b_{X,Y}` then the target of `Σ_{g,f}⁻¹` is the target of `Σ_{f,g}` then `b_{X',Y'}` (`h₂ ; h₂'⁻¹`). -/
theorem braid_comp_interchanger_target {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    braid X Y ≫ ((g ⊗ₘ 𝟙 X) ≫ (𝟙 Y' ⊗ₘ f)) = ((𝟙 X ⊗ₘ g) ≫ (f ⊗ₘ 𝟙 Y')) ≫ braid X' Y' :=
  (braid_comp_split_tensorHom f g).trans (split_comp_braid_eq_braid_comp_tensorHom f g).symm

/-- **(F') The braid slide of the interchanger**: `Σ_{f,g} ▷ b_{X',Y'} = eqToHom p₁ ≫ b_{X,Y} ◁ Σ_{g,f}⁻¹ ≫ eqToHom p₂` — the two
readings (ii) and (ii)' of `b_{(f,g)}` compared (requested by G2's pair-swap hand: `Σ` is not of the shape `⊗.map₂ (θ ×ₘ 𝟙)` that the
Laws module's (F) covers). -/
theorem interchanger_whiskerRight_braid {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (interchanger f g).hom ▷ braid X' Y' =
      eqToHom (interchanger_source_comp_braid f g) ≫ braid X Y ◁ (interchanger g f).inv ≫
        eqToHom (braid_comp_interchanger_target f g) := by
  have h := braidNat_hom_eq_interchanger f g
  rw [braidNat_eq_interchanger_whiskerRight] at h
  simp only [Iso.trans_hom, eqToIso.hom, whiskerRightIso_hom] at h
  calc (interchanger f g).hom ▷ braid X' Y'
      = eqToHom (tensorHom_comp_braid_split' f g).symm ≫
          (eqToHom (tensorHom_comp_braid_split' f g) ≫ (interchanger f g).hom ▷ braid X' Y' ≫
            eqToHom (split_comp_braid_eq_braid_comp_tensorHom f g)) ≫
          eqToHom (split_comp_braid_eq_braid_comp_tensorHom f g).symm := by simp
    _ = _ := by rw [h]; simp

/-- (F') in `inv` form: `Σ_{f,g}⁻¹ ▷ b_{X',Y'} = eqToHom p₂⁻¹ ≫ b_{X,Y} ◁ Σ_{g,f} ≫ eqToHom p₁⁻¹`. -/
theorem interchanger_inv_whiskerRight_braid {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (interchanger f g).inv ▷ braid X' Y' =
      eqToHom (braid_comp_interchanger_target f g).symm ≫ braid X Y ◁ (interchanger g f).hom ≫
        eqToHom (interchanger_source_comp_braid f g).symm := by
  have h := interchanger_whiskerRight_braid f g
  calc (interchanger f g).inv ▷ braid X' Y'
      = (interchanger f g).inv ▷ braid X' Y' ≫ (interchanger f g).hom ▷ braid X' Y' ≫
          (eqToHom (braid_comp_interchanger_target f g).symm ≫ braid X Y ◁ (interchanger g f).hom ≫
            eqToHom (interchanger_source_comp_braid f g).symm) := by rw [h]; simp
    _ = _ := by simp

/-- The twin of (F'): `b_{X,Y} ◁ Σ_{g,f} = eqToHom p₂ ≫ Σ_{f,g}⁻¹ ▷ b_{X',Y'} ≫ eqToHom p₁`. -/
theorem braid_whiskerLeft_interchanger {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    braid X Y ◁ (interchanger g f).hom =
      eqToHom (braid_comp_interchanger_target f g) ≫ (interchanger f g).inv ▷ braid X' Y' ≫
        eqToHom (interchanger_source_comp_braid f g) := by
  rw [interchanger_inv_whiskerRight_braid]; simp

end BraidedMonoidalBicategory

end Braiding

end Cattrace
