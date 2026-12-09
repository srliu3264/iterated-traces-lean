import Cattrace.Bicategory.Monoidal.Symmetric

/-!
# The naturality 2-cell of the braiding, conjugated through the syllepsis

DAG node `lem_braiding_naturality_conjugate`. Let `B` be a symmetric monoidal bicategory
(`Cattrace.SymmetricMonoidalBicategory`; Campbell–Ponto Definition 6.10, Stay's definition through
`def_braided_monoidal_bicategory`, `def_sylleptic_monoidal_bicategory`,
`def_symmetric_monoidal_bicategory`). For 1-cells `f : X ⟶ X'`, `g : Y ⟶ Y'` the naturality 2-cell
`b_{(f,g)} : (f ⊗ g) ⊙ b_{X',Y'} ⇒ b_{X,Y} ⊙ (g ⊗ f)` of the braiding equals the conjugate of the
inverse of `b_{(g,f)}` by the braidings through the syllepsis:

`b_{(f,g)} = l⁻¹ ; (ν_{X,Y}⁻¹ ▷ ((f ⊗ g) ⊙ b_{X',Y'})) ; (b_{X,Y} ◁ (b_{(g,f)}⁻¹ ▷ b_{X',Y'})) ;
((b_{X,Y} ⊙ (g ⊗ f)) ◁ ν_{Y',X'}) ; r`

as 2-cells `(f ⊗ g) ⊙ b_{X',Y'} ⇒ b_{X,Y} ⊙ (g ⊗ f)`: crossing a 1-cell over the braiding `b_{X,Y}`
one way (`b_{(f,g)}`) is the same as creating the pair `b_{X,Y} ⊙ b_{Y,X}` on its left by `ν_{X,Y}⁻¹`,
crossing the other way over `b_{Y,X}` (`b_{(g,f)}⁻¹`) and cancelling the pair `b_{Y',X'} ⊙ b_{X',Y'}` on
its right by `ν_{Y',X'}`. Exchanging `(f, g)` and `(g, f)` gives the same statement for `b_{(g,f)}`.
It uses only two axioms of the symmetric monoidal structure: the modification condition of the
syllepsis (S1) and the symmetry axiom (S2); the hexagon modifications and their axioms do not enter.

Source: the agent's statement (`proof_source.by = "agent"`): the paper draws both sides as one
circuit diagram (Figure `fig:penumbra_maps_B`, subfigures `spl`, `uspl`, `ruspl`:
`literature/iterated_traces-src/II-four_shadows_maps.tex`, a 1-cell moved from one strand to the
other across a crossing, the crossings created and cancelled "by coherence"), and the diagram
calculus is out of scope; the equation follows from the syllepsis being a modification and from the
symmetry axiom of Definition 6.10 (`iterated_traces.tex` lines 1076-1079), i.e. Stay, *Compact
closed bicategories* (`literature/stay-compact-closed-bicategories/src/ccb.tex`), sylleptic (lines
1942-1956) and symmetric (lines 2088-2126). It is the bicategorical form of Mathlib's
`SymmetricCategory.braiding_swap_eq_inv_braiding` combined with `braiding_naturality`. Used by the
penumbra squares (P1), (P2) of Theorem 6.18 (`lem_penumbra_B_P1`, `lem_penumbra_B_P2`), the
3-fold twisting lemmas (`lem_left/right_composite_eq_3_fold_twisting`, `lem_compare_3_shadows_*`),
`lem_syllepsis_insert_either_side` and `lem_unit_endomorphism_braiding_comparison`.

## Conventions, and the node's letters in the library

Composition is diagrammatic, `f ≫ g` = "`f` then `g`" (the node's `f ⊙ g`), `≫` on 2-cells is the
node's `;`, `◁` and `▷` the whiskerings; `X ⊗ Y`, `f ⊗ₘ g` are the tensor of 0-cells and 1-cells
(`Cattrace.Bicategory.Monoidal.Basic`). The node leaves the associators of `B` implicit; here they
are written by name, `Bicategory.associator`, with the unitors `Bicategory.leftUnitor`,
`Bicategory.rightUnitor` (Mathlib's `α_`, `λ_`, `ρ_`).

* `b_{X,Y}` is `braid X Y : X ⊗ Y ⟶ Y ⊗ X` (`Cattrace.BraidedMonoidalBicategory.braid`);
* `b_{(f,g)}` is `braidNat f g : (f ⊗ₘ g) ≫ braid X' Y' ≅ braid X Y ≫ (g ⊗ₘ f)` (Mathlib's direction,
  as in the node), so `b_{(g,f)}⁻¹` is `(braidNat g f).inv : braid Y X ≫ (f ⊗ₘ g) ⟶ (g ⊗ₘ f) ≫ braid Y' X'`;
* `ν_{X,Y}` is `syllepsis X Y : braid X Y ≫ braid Y X ≅ 𝟙 (X ⊗ Y)`
  (`Cattrace.SyllepticMonoidalBicategory.syllepsis`), with `ν_{X,Y}⁻¹ = (syllepsis X Y).inv`;
* (S1), the modification condition of `ν` at `(f, g)`, is the axiom
  `SyllepticMonoidalBicategoryStruct.syllepsis_naturality f g`:
  `(f ⊗ₘ g) ◁ (syllepsis X' Y').hom ≫ (ρ_ (f ⊗ₘ g)).hom ≫ (λ_ (f ⊗ₘ g)).inv =
  (syllepsisSrcNat f g).hom ≫ (syllepsis X Y).hom ▷ (f ⊗ₘ g)`, where
  `syllepsisSrcNat f g = compNat (braidNat f g) (braidNat g f)` is the pasting
  `(α_ (f ⊗ₘ g) b_{X',Y'} b_{Y',X'}).inv ≫ (braidNat f g).hom ▷ b_{Y',X'} ≫ (α_ b_{X,Y} (g ⊗ₘ f) b_{Y',X'}).hom ≫
  b_{X,Y} ◁ (braidNat g f).hom ≫ (α_ b_{X,Y} b_{Y,X} (f ⊗ₘ g)).inv`
  (the node's `(b_{(f,g)} ▷ b_{Y',X'}) ; (b_{X,Y} ◁ b_{(g,f)})` with the associators, and the node's
  `l_{f ⊗ g}` moved to the other side as `(λ_ _).inv`);
* (S2), the symmetry axiom, is `SymmetricMonoidalBicategory.syllepsis_symmetry X Y`:
  `(syllepsis X Y).hom ▷ braid X Y ≫ (λ_ (braid X Y)).hom =
  (α_ (braid X Y) (braid Y X) (braid X Y)).hom ≫ braid X Y ◁ (syllepsis Y X).hom ≫ (ρ_ (braid X Y)).hom`.

## Main declarations

* `Cattrace.SymmetricMonoidalBicategory.braidNat_conjugate_aux`: the computation in any bicategory, for
  1-cells `b, br, b', br', F, G` and 2-isomorphisms `β : F ≫ b' ≅ b ≫ G`, `β' : G ≫ br' ≅ br ≫ F`,
  `ν : b ≫ br ≅ 𝟙`, `ν'' : b' ≫ br' ≅ 𝟙`, `ν' : br' ≫ b' ≅ 𝟙` with (S1) and (S2) as hypotheses: the node's
  steps 2-5 ((S1) solved for `b ◁ β'` and inverted; the two `ν` cancelled; the interchange law
  `whisker_exchange` and `rightUnitor_naturality`; `Ξ = 𝟙` from (S2)), the coherence between the steps by
  Mathlib's `bicategory` tactic.
* `Cattrace.SymmetricMonoidalBicategory.braidNat_conjugate f g`, the equation above with the
  associators inserted: the instance of the helper at `braidNat f g`, `braidNat g f`, the three
  syllepsis components, `syllepsis_naturality f g` (with `syllepsisSrcNat`, `compNat` unfolded) and
  `syllepsis_symmetry X' Y'`. No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans

namespace Cattrace.SymmetricMonoidalBicategory

open MonoidalBicategory BraidedMonoidalBicategory SyllepticMonoidalBicategory

section Aux

variable {C : Type u} [Bicategory.{w, v} C]

/-- The computation behind `braidNat_conjugate`, in any bicategory `C` (DAG node
`lem_braiding_naturality_conjugate`, steps 2-5). Given 1-cells `b : P ⟶ Q`, `br : Q ⟶ P`, `b' : P' ⟶ Q'`,
`br' : Q' ⟶ P'`, `F : P ⟶ P'`, `G : Q ⟶ Q'` and 2-isomorphisms `β : F ≫ b' ≅ b ≫ G` (the node's `b_{(f,g)}`),
`β' : G ≫ br' ≅ br ≫ F` (`b_{(g,f)}`), `ν : b ≫ br ≅ 𝟙` (`ν_{X,Y}`), `ν'' : b' ≫ br' ≅ 𝟙` (`ν_{X',Y'}`),
`ν' : br' ≫ b' ≅ 𝟙` (`ν_{Y',X'}`) satisfying (S1), the modification condition
`(F ◁ ν'') ; r_F ; l_F⁻¹ = a⁻¹ ; (β ▷ br') ; a ; (b ◁ β') ; a⁻¹ ; (ν ▷ F)`, and (S2), the symmetry
`(ν'' ▷ b') ; l_{b'} = a ; (b' ◁ ν') ; r_{b'}`, one has
`β = l⁻¹ ; (ν⁻¹ ▷ (F ⊙ b')) ; a ; b ◁ (a⁻¹ ; (β'⁻¹ ▷ b') ; a ; (G ◁ ν') ; r)`.

Proof: `S1sol` solves (S1) for `b ◁ β'` (step 2), `S1inv` inverts it (`cancel_epi` along the invertible
`b ◁ β'`); `xi` is `Ξ = 𝟙_{b'}` by (S2) (step 5). Then the right side is rewritten: `whisker_assoc_symm`
and `S1inv` substitute (step 3); a coherence step (`bicategory`) brings the two `ν` together, which
cancel (`inv_hom_whiskerRight`), and puts `β ▷ (br' ⊙ b')` before `(b ⊙ G) ◁ ν'`; the interchange law
`whisker_exchange` and `rightUnitor_naturality` move `β` to the end (step 4); a second coherence step
shows that everything before `β` is `F ◁ Ξ` (step 5), and `xi` finishes. Only the bicategory structure
of `C` is used. -/
theorem braidNat_conjugate_aux {P P' Q Q' : C} {b : P ⟶ Q} {br : Q ⟶ P} {b' : P' ⟶ Q'}
    {br' : Q' ⟶ P'} {F : P ⟶ P'} {G : Q ⟶ Q'} (β : F ≫ b' ≅ b ≫ G) (β' : G ≫ br' ≅ br ≫ F)
    (ν : b ≫ br ≅ 𝟙 P) (ν'' : b' ≫ br' ≅ 𝟙 P') (ν' : br' ≫ b' ≅ 𝟙 Q')
    (S1 : F ◁ ν''.hom ≫ (ρ_ F).hom ≫ (λ_ F).inv =
      (α_ F b' br').inv ≫ β.hom ▷ br' ≫ (α_ b G br').hom ≫ b ◁ β'.hom ≫ (α_ b br F).inv ≫
        ν.hom ▷ F)
    (S2 : ν''.hom ▷ b' ≫ (λ_ b').hom = (α_ b' br' b').hom ≫ b' ◁ ν'.hom ≫ (ρ_ b').hom) :
    β.hom =
      (λ_ (F ≫ b')).inv ≫ ν.inv ▷ (F ≫ b') ≫ (α_ b br (F ≫ b')).hom ≫
        b ◁ ((α_ br F b').inv ≫ β'.inv ▷ b' ≫ (α_ G br' b').hom ≫ G ◁ ν'.hom ≫ (ρ_ G).hom) := by
  -- Step 2: (S1) solved for `b ◁ β'`, then inverted.
  have S1sol : b ◁ β'.hom = (α_ b G br').inv ≫ β.inv ▷ br' ≫ (α_ F b' br').hom ≫
      F ◁ ν''.hom ≫ (ρ_ F).hom ≫ (λ_ F).inv ≫ ν.inv ▷ F ≫ (α_ b br F).hom := by
    rw [reassoc_of% S1]
    simp
  have S1inv : b ◁ β'.inv = (α_ b br F).inv ≫ ν.hom ▷ F ≫ (λ_ F).hom ≫ (ρ_ F).inv ≫
      F ◁ ν''.inv ≫ (α_ F b' br').inv ≫ β.hom ▷ br' ≫ (α_ b G br').hom := by
    rw [← cancel_epi (b ◁ β'.hom), whiskerLeft_hom_inv, S1sol]
    simp
  -- Step 5: `Ξ = 𝟙`, by (S2).
  have xi : (λ_ b').inv ≫ ν''.inv ▷ b' ≫ (α_ b' br' b').hom ≫ b' ◁ ν'.hom ≫ (ρ_ b').hom =
      𝟙 b' := by
    rw [← S2]
    simp
  symm
  -- Step 3: substitute `S1inv` into the right side.
  simp only [whiskerLeft_comp]
  rw [whisker_assoc_symm, S1inv]
  calc _ = (λ_ (F ≫ b')).inv ≫ (α_ (𝟙 P) F b').inv ≫ (ν.inv ▷ F ≫ ν.hom ▷ F) ▷ b' ≫
          ((λ_ F).hom ≫ (ρ_ F).inv) ▷ b' ≫ (F ◁ ν''.inv) ▷ b' ≫ (α_ F (b' ≫ br') b').hom ≫
          F ◁ (α_ b' br' b').hom ≫ (α_ F b' (br' ≫ b')).inv ≫ β.hom ▷ (br' ≫ b') ≫
          (b ≫ G) ◁ ν'.hom ≫ (ρ_ (b ≫ G)).hom := by
        bicategory
    -- the two `ν` cancel; Step 4: the interchange law and the naturality of the right unitor.
    _ = (λ_ (F ≫ b')).inv ≫ (α_ (𝟙 P) F b').inv ≫ ((λ_ F).hom ≫ (ρ_ F).inv) ▷ b' ≫
          (F ◁ ν''.inv) ▷ b' ≫ (α_ F (b' ≫ br') b').hom ≫ F ◁ (α_ b' br' b').hom ≫
          (α_ F b' (br' ≫ b')).inv ≫ (F ≫ b') ◁ ν'.hom ≫ (ρ_ (F ≫ b')).hom ≫ β.hom := by
        rw [inv_hom_whiskerRight, id_whiskerRight, Category.id_comp, ← whisker_exchange_assoc,
          rightUnitor_naturality]
    -- Step 5: everything before `β` is `F ◁ Ξ`.
    _ = F ◁ ((λ_ b').inv ≫ ν''.inv ▷ b' ≫ (α_ b' br' b').hom ≫ b' ◁ ν'.hom ≫ (ρ_ b').hom) ≫
          β.hom := by
        bicategory
    _ = β.hom := by rw [xi, whiskerLeft_id, Category.id_comp]

end Aux

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategoryWeak B]

/-- DAG node `lem_braiding_naturality_conjugate`: in a symmetric monoidal bicategory, for
`f : X ⟶ X'` and `g : Y ⟶ Y'`, the naturality 2-cell `b_{(f,g)} = (braidNat f g).hom :
(f ⊗ g) ⊙ b_{X',Y'} ⇒ b_{X,Y} ⊙ (g ⊗ f)` of the braiding equals

`l⁻¹ ; (ν_{X,Y}⁻¹ ▷ ((f ⊗ g) ⊙ b_{X',Y'})) ; a ; b_{X,Y} ◁ (a⁻¹ ; (b_{(g,f)}⁻¹ ▷ b_{X',Y'}) ; a ;
((g ⊗ f) ◁ ν_{Y',X'}) ; r)`,

the right side running `(f ⊗ g) ⊙ b_{X',Y'} ⇒ 𝟙 ⊙ ((f ⊗ g) ⊙ b_{X',Y'}) ⇒ (b_{X,Y} ⊙ b_{Y,X}) ⊙ ((f ⊗ g)
⊙ b_{X',Y'}) ⇒ b_{X,Y} ⊙ (b_{Y,X} ⊙ ((f ⊗ g) ⊙ b_{X',Y'})) ⇒ b_{X,Y} ⊙ ((b_{Y,X} ⊙ (f ⊗ g)) ⊙ b_{X',Y'}) ⇒
b_{X,Y} ⊙ (((g ⊗ f) ⊙ b_{Y',X'}) ⊙ b_{X',Y'}) ⇒ b_{X,Y} ⊙ ((g ⊗ f) ⊙ (b_{Y',X'} ⊙ b_{X',Y'})) ⇒
b_{X,Y} ⊙ ((g ⊗ f) ⊙ 𝟙) ⇒ b_{X,Y} ⊙ (g ⊗ f)`. This is the node's right side
`l⁻¹ ; (ν_{X,Y}⁻¹ ▷ −) ; (b_{X,Y} ◁ (b_{(g,f)}⁻¹ ▷ b_{X',Y'})) ; ((b_{X,Y} ⊙ (g ⊗ f)) ◁ ν_{Y',X'}) ; r`
with the associators of `B` inserted where the bracketing requires (the node leaves them implicit;
the last two factors are rebracketed as `b_{X,Y} ◁ ((g ⊗ f) ◁ ν_{Y',X'}) ; b_{X,Y} ◁ r_{g ⊗ f}`, equal to
the node's `((b_{X,Y} ⊙ (g ⊗ f)) ◁ ν_{Y',X'}) ; r_{b_{X,Y} ⊙ (g ⊗ f)}` by `rightUnitor_comp` and the
naturality of the associator).

**Proof** (the node's steps 1-5; the agent's, from (S1) and (S2) alone; formalized as
`braidNat_conjugate_aux`, which carries steps 2-5 in any bicategory, instantiated here).

* Step 1, notation. `β := (braidNat f g).hom`, `β' := (braidNat g f).hom`, `Θ` the right side;
  `F := f ⊗ₘ g`, `G := g ⊗ₘ f`, `b := braid X Y`, `b_r := braid Y X`, `b' := braid X' Y'`,
  `b'_r := braid Y' X'`, `ν := syllepsis X Y`, `ν' := syllepsis Y' X'`, `ν'' := syllepsis X' Y'`. (S1)
  is `syllepsis_naturality f g`, with `syllepsisSrcNat f g = compNat (braidNat f g) (braidNat g f)`
  the pasting `a⁻¹ ; (β ▷ b'_r) ; a ; (b ◁ β') ; a⁻¹`; (S2) at `(X', Y')` is
  `syllepsis_symmetry X' Y'`. Whiskering is functorial for vertical composition and compatible with
  rebracketing (the coherence theorem for bicategories, Mathlib's `bicategory` tactic).
* Step 2, solve (S1) for the whiskered `β'`. All 2-cells in (S1) are invertible, so (S1) gives
  `b ◁ β' = a⁻¹ ; (β⁻¹ ▷ b'_r) ; a ; (F ◁ ν''.hom) ; r_F ; l_F⁻¹ ; (ν.inv ▷ F) ; a` (as 2-cells
  `b ⊙ (G ⊙ b'_r) ⇒ b ⊙ (b_r ⊙ F)`) and, inverting (whiskering by `b` is a functor, so
  `b ◁ β'⁻¹ = (b ◁ β')⁻¹`), `b ◁ β'⁻¹ = a⁻¹ ; (ν.hom ▷ F) ; l_F ; r_F⁻¹ ; (F ◁ ν''.inv) ; a⁻¹ ;
  (β ▷ b'_r) ; a`.
* Step 3, substitute into `Θ`, whiskering step 2 on the right by `b'`: the factor
  `ν.inv ▷ (F ⊙ b')` of `Θ` and the factor `(ν.hom ▷ F) ▷ b'` coming from step 2 cancel up to
  associators, and `l_{F ⊙ b'}⁻¹ ; (l_F ▷ b') = id` up to the associator (`leftUnitor_comp`). Hence
  `Θ = ((r_F⁻¹ ; (F ◁ ν''.inv)) ▷ b') ; (β ▷ (b'_r ⊙ b')) ; ((b ⊙ G) ◁ ν'.hom) ; r_{b ⊙ G}`.
* Step 4, interchange law: `β` acts on the factor `F ⊙ b'` and `ν'` on the factor `b'_r ⊙ b'` to its
  right, so `(β ▷ (b'_r ⊙ b')) ; ((b ⊙ G) ◁ ν'.hom) = ((F ⊙ b') ◁ ν'.hom) ; (β ▷ 𝟙)`
  (`whisker_exchange`); and `(β ▷ 𝟙) ; r_{b ⊙ G} = r_{F ⊙ b'} ; β` (`rightUnitor_naturality`). Hence
  `Θ = ((r_F⁻¹ ; (F ◁ ν''.inv)) ▷ b') ; ((F ⊙ b') ◁ ν'.hom) ; r_{F ⊙ b'} ; β`.
* Step 5, everything before `β` is `F ◁ Ξ` with
  `Ξ := l_{b'}⁻¹ ; (ν''.inv ▷ b') ; a ; (b' ◁ ν'.hom) ; r_{b'} : b' ⇒ b'`, because
  `r_F⁻¹ ▷ b' = F ◁ l_{b'}⁻¹` up to the associator (the triangle axiom) and
  `r_{F ⊙ b'} = a ; (F ◁ r_{b'})` (`rightUnitor_comp`). By (S2) at `(X', Y')`,
  `(ν''.hom ▷ b') ; l_{b'} = a ; (b' ◁ ν'.hom) ; r_{b'}`, so
  `Ξ = l_{b'}⁻¹ ; (ν''.inv ▷ b') ; (ν''.hom ▷ b') ; l_{b'} = 𝟙_{b'}`. Hence `Θ = (F ◁ 𝟙) ; β = β`. ∎ -/
theorem braidNat_conjugate {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    (braidNat f g).hom =
      (Bicategory.leftUnitor ((f ⊗ₘ g) ≫ braid X' Y')).inv ≫
        (syllepsis X Y).inv ▷ ((f ⊗ₘ g) ≫ braid X' Y') ≫
        (Bicategory.associator (braid X Y) (braid Y X) ((f ⊗ₘ g) ≫ braid X' Y')).hom ≫
        braid X Y ◁
          ((Bicategory.associator (braid Y X) (f ⊗ₘ g) (braid X' Y')).inv ≫
            (braidNat g f).inv ▷ braid X' Y' ≫
            (Bicategory.associator (g ⊗ₘ f) (braid Y' X') (braid X' Y')).hom ≫
            (g ⊗ₘ f) ◁ (syllepsis Y' X').hom ≫
            (Bicategory.rightUnitor (g ⊗ₘ f)).hom) := by
  have S1 := SyllepticMonoidalBicategoryStructWeak.syllepsis_naturality f g
  simp only [syllepsisSrcNat, compNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at S1
  exact braidNat_conjugate_aux (braidNat f g) (braidNat g f) (syllepsis X Y) (syllepsis X' Y')
    (syllepsis Y' X') S1 (SymmetricMonoidalBicategoryWeak.syllepsis_symmetry X' Y')

end Cattrace.SymmetricMonoidalBicategory
