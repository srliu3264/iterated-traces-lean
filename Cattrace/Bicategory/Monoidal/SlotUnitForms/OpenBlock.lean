import Cattrace.Bicategory.Monoidal.SlotUnitForms.BrickNatSink

/-!
# The 1→2 brick on the flat chain (part `SlotUnitForms.OpenBlock`)

A part module of `Cattrace.Bicategory.Monoidal.SlotUnitForms` (G3 worker a7c52, 2026-10-26, for the side-B stage square
`g1eBStg29WBlk4` and G2's walk block `24Blk228`): how a generated *opening* cell — one letter rewritten into two
(`θ : s ≅ s₁' ≫ s₂'`, in the generated shape `whiskerRightIso θ _ ≪≫ α_ _ _ _`) — is read on the flat chain of a word.

* `IsModif.conjUpper`: isomorphisms of the upper words pass through the modification axiom (the twin of
  `IsModif.conjLower`);
* `front_open_comm`: a 1→2 cell on the front factor commutes with any 2-cell on the tail (the "disjoint factors" square of
  an opening cell, the twin of `front_cell_comm`);
* `open_rest_of`: a 1→2 brick whose squares satisfy the modification axiom (`IsModif n (compNat n₁' n₂') θ.hom θ'.hom`,
  `n` the letter across the closed word, `n₁'`, `n₂'` across the two new letters), read on the flat chain: the inverse
  square then the opening after the letter equals the opening before the letter then the two inverse squares;
* `open_block_of`: the same with a far letter swapped past the carried letter first (the shape of the stage squares
  `swap:P,Ed · ~swap:Zs,Ed · open = open · ~swap:P,Ed · ~swap:C7,Ed · ~swap:E8,Ed`), with a continuation so that the
  identity rewrites at the end of a chain;
* `IsModif.tlComp₁₂`: lifting a 1→2 axiom through `U_X ⊗ −` (the squares become `tlComp₂₂ X`, the openings `tlComp₁₂ X`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Shapes

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Isomorphisms `e : s₀ ≅ s`, `e' : s₀' ≅ s'` of the upper words pass through the modification axiom when the upper
2-cell is transported along them (`e ≫ θ = θ₀ ≫ e'`). -/
theorem IsModif.conjUpper {P Q R S : B} {x : P ⟶ Q} {y : S ⟶ R} {s s' : Q ⟶ R} {t t' : P ⟶ S} {n : x ≫ s ≅ t ≫ y}
    {n' : x ≫ s' ≅ t' ≫ y} {θ : s ⟶ s'} {θ' : t ⟶ t'} (h : IsModif n n' θ θ') {s₀ s₀' : Q ⟶ R} (e : s₀ ≅ s)
    (e' : s₀' ≅ s') {θ₀ : s₀ ⟶ s₀'} (nat : e.hom ≫ θ = θ₀ ≫ e'.hom) :
    IsModif (whiskerLeftIso x e ≪≫ n) (whiskerLeftIso x e' ≪≫ n') θ₀ θ' := by
  unfold IsModif at *
  simp only [Iso.trans_hom, whiskerLeftIso_hom]
  rw [← whiskerLeft_comp_assoc, ← nat, whiskerLeft_comp_assoc, h, Category.assoc]

/-- A 1→2 cell `c` on the front factor of a word commutes with any 2-cell `θ` on the tail (whisker exchange and the
naturality of the associator): the "disjoint factors" square for a generated opening cell. -/
theorem front_open_comm {P Q S U : B} {a : P ⟶ Q} {a' : P ⟶ S} {b' : S ⟶ Q} (c : a ⟶ a' ≫ b') {t t' : Q ⟶ U}
    (θ : t ⟶ t') :
    c ▷ t ≫ (α_ a' b' t).hom ≫ a' ◁ (b' ◁ θ) = a ◁ θ ≫ c ▷ t' ≫ (α_ a' b' t').hom := by
  rw [← associator_naturality_right, ← whisker_exchange_assoc]

/-- **A 1→2 brick read on the flat chain**: for an opening `θ : s ≅ s₁' ≫ s₂'` (bare) and `θ' : t ≅ t₁' ≫ t₂'` (slot side)
satisfying the modification axiom with the squares `n` (the letter across `s`) and `n₁'`, `n₂'` (across the two new
letters), the inverse square followed by the opening after the letter equals the opening before the letter followed by
the two inverse squares — in the generated shapes, whiskered by `rest`. -/
theorem open_rest_of {P Q R S T U Z : B} {x : P ⟶ Q} {s : Q ⟶ R} {s₁' : Q ⟶ T} {s₂' : T ⟶ R} {t : P ⟶ S} {y : S ⟶ R}
    {t₁' : P ⟶ U} {x₁' : U ⟶ T} {t₂' : U ⟶ S} {n : x ≫ s ≅ t ≫ y} {n₁' : x ≫ s₁' ≅ t₁' ≫ x₁'}
    {n₂' : x₁' ≫ s₂' ≅ t₂' ≫ y} {θ : s ≅ s₁' ≫ s₂'} {θ' : t ≅ t₁' ≫ t₂'}
    (h : IsModif n (compNat n₁' n₂') θ.hom θ'.hom) (rest : R ⟶ Z) :
    ((α_ _ _ _).inv ≫ n.inv ▷ rest ≫ (α_ _ _ _).hom) ≫ x ◁ (θ.hom ▷ rest ≫ (α_ _ _ _).hom) =
      (θ'.hom ▷ (y ≫ rest) ≫ (α_ _ _ _).hom) ≫
        t₁' ◁ ((α_ _ _ _).inv ≫ n₂'.inv ▷ rest ≫ (α_ _ _ _).hom) ≫
        ((α_ _ _ _).inv ≫ n₁'.inv ▷ (s₂' ≫ rest) ≫ (α_ _ _ _).hom) := by
  have H := h.eq
  simp only [compNat_hom] at H
  have key : n.inv ≫ x ◁ θ.hom =
      θ'.hom ▷ y ≫ (α_ t₁' t₂' y).hom ≫ t₁' ◁ n₂'.inv ≫ (α_ t₁' x₁' s₂').inv ≫ n₁'.inv ▷ s₂' ≫
        (α_ x s₁' s₂').hom := by
    rw [Iso.inv_comp_eq, ← cancel_mono ((α_ x s₁' s₂').inv ≫ n₁'.hom ▷ s₂' ≫ (α_ t₁' x₁' s₂').hom ≫
      t₁' ◁ n₂'.hom ≫ (α_ t₁' t₂' y).inv)]
    simp only [Category.assoc]
    rw [H]
    simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc,
      Iso.hom_inv_id, Category.comp_id]
  calc _ = (α_ t y rest).inv ≫ (n.inv ≫ x ◁ θ.hom) ▷ rest ≫ (α_ x (s₁' ≫ s₂') rest).hom ≫
        x ◁ (α_ s₁' s₂' rest).hom := by bicategory
    _ = (α_ t y rest).inv ≫ (θ'.hom ▷ y ≫ (α_ t₁' t₂' y).hom ≫ t₁' ◁ n₂'.inv ≫ (α_ t₁' x₁' s₂').inv ≫
          n₁'.inv ▷ s₂' ≫ (α_ x s₁' s₂').hom) ▷ rest ≫ (α_ x (s₁' ≫ s₂') rest).hom ≫
        x ◁ (α_ s₁' s₂' rest).hom := by rw [key]
    _ = _ := by bicategory

/-- **The opening block on the flat chain, with the far letter**: the letter `y₀` swapped past `pc` (any 2-cell `σ`), the
inverse square of the letter across the slot word `t`, the bare opening after the letter — equals the slot opening first,
the swap on the two new letters' tail, and the two inverse squares (`open_rest_of`, `front_open_comm`). With a continuation
`k`, so that the rewrites apply at the end of a chain. -/
theorem open_block_of {P Q R S T U V W Z : B} {x : P ⟶ Q} {s : Q ⟶ R} {s₁' : Q ⟶ T} {s₂' : T ⟶ R} {t : P ⟶ S}
    {y : S ⟶ R} {t₁' : P ⟶ U} {x₁' : U ⟶ T} {t₂' : U ⟶ S} {n : x ≫ s ≅ t ≫ y} {n₁' : x ≫ s₁' ≅ t₁' ≫ x₁'}
    {n₂' : x₁' ≫ s₂' ≅ t₂' ≫ y} {θ : s ≅ s₁' ≫ s₂'} {θ' : t ≅ t₁' ≫ t₂'}
    (h : IsModif n (compNat n₁' n₂') θ.hom θ'.hom) {pc : S ⟶ V} {y₀ : V ⟶ W} {pc' : R ⟶ W}
    (σ : pc ≫ y₀ ⟶ y ≫ pc') (r : W ⟶ Z) {f : P ⟶ Z} (k : (x ≫ (s₁' ≫ (s₂' ≫ (pc' ≫ r)))) ⟶ f) :
    t ◁ ((α_ _ _ _).inv ≫ σ ▷ r ≫ (α_ _ _ _).hom) ≫
        ((α_ _ _ _).inv ≫ n.inv ▷ (pc' ≫ r) ≫ (α_ _ _ _).hom) ≫
        x ◁ (θ.hom ▷ (pc' ≫ r) ≫ (α_ _ _ _).hom) ≫ k =
      (θ'.hom ▷ (pc ≫ (y₀ ≫ r)) ≫ (α_ _ _ _).hom) ≫
        t₁' ◁ (t₂' ◁ ((α_ _ _ _).inv ≫ σ ▷ r ≫ (α_ _ _ _).hom)) ≫
        t₁' ◁ ((α_ _ _ _).inv ≫ n₂'.inv ▷ (pc' ≫ r) ≫ (α_ _ _ _).hom) ≫
        ((α_ _ _ _).inv ≫ n₁'.inv ▷ (s₂' ≫ (pc' ≫ r)) ≫ (α_ _ _ _).hom) ≫ k := by
  rw [← Category.assoc ((α_ _ _ _).inv ≫ n.inv ▷ (pc' ≫ r) ≫ (α_ _ _ _).hom), open_rest_of h (pc' ≫ r)]
  simp only [Category.assoc]
  rw [← reassoc_of% front_open_comm θ'.hom ((α_ _ _ _).inv ≫ σ ▷ r ≫ (α_ _ _ _).hom)]

end Shapes

namespace MonoidalBicategory

section Lift

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B]

/-- **Lifting a 1→2 modification axiom through `U_X ⊗ −`**: the square and the opening become their `tlComp₂₂ X`,
`tlComp₁₂ X` images (`tlWhisk_isModif`, the inverse tensorator). -/
theorem IsModif.tlComp₁₂ (X : B) {P Q R S T U : B} {x : P ⟶ Q} {s : Q ⟶ R} {s₁' : Q ⟶ T} {s₂' : T ⟶ R} {t : P ⟶ S}
    {y : S ⟶ R} {t₁' : P ⟶ U} {x₁' : U ⟶ T} {t₂' : U ⟶ S} {n : x ≫ s ≅ t ≫ y} {n₁' : x ≫ s₁' ≅ t₁' ≫ x₁'}
    {n₂' : x₁' ≫ s₂' ≅ t₂' ≫ y} {θ : s ≅ s₁' ≫ s₂'} {θ' : t ≅ t₁' ≫ t₂'}
    (h : IsModif n (compNat n₁' n₂') θ.hom θ'.hom) :
    IsModif (MonoidalBicategory.tlComp₂₂ X n) (compNat (MonoidalBicategory.tlComp₂₂ X n₁') (MonoidalBicategory.tlComp₂₂ X n₂'))
      (tlComp₁₂ X θ).hom (tlComp₁₂ X θ').hom := by
  have h' := IsModif.trans (A := tlWhisk X θ) (A' := tlWhisk X θ') (B := (tensorLeftComp X s₁' s₂').symm)
    (B' := (tensorLeftComp X t₁' t₂').symm) (tlWhisk_isModif X h) (tensorLeftComp_inv_isModif X n₁' n₂')
  rw [← tlComp₂₂_eq_whiskerNatLeft, ← tlComp₂₂_eq_whiskerNatLeft, ← tlComp₂₂_eq_whiskerNatLeft] at h'
  exact h'

end Lift

end MonoidalBicategory

end Cattrace
