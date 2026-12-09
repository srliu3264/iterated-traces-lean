import Cattrace.Bicategory.Monoidal.GraySwallowtailForm
import Cattrace.Bicategory.Monoidal.Gray.InterchangerNaturality

/-!
# The right side of (★'): `l_g⁻¹ ; (β ▷ g) ; K_R` (Gray monoid)

DAG node `lem_gray_swallowtail_right_side` (step 5 of `pstragowski_thm_strictification_gray_case`). Source:
P. Pstrągowski, *On dualizable objects in monoidal bicategories, framed surfaces and the Cobordism Hypothesis*
(arXiv:1411.6691), proof of Theorem `thm:strictification_for_dual_pairs`, lines 1050-1100: "then using the
naturality of the interchanger exactly like we did during the manipulation of the left hand side", with the
pasting diagram (`β` on the left-hand `R`-strand, then `Σ_{c,(Re)(cR)}`, then `R ⊗ Σ_{e,e}`).

Setting: `B` a Gray monoid (`[MonoidalBicategory B] [IsGrayMonoid B]`, `Cattrace.Bicategory.Monoidal.Gray`), `p` a
dual pair `(L, R, e, c, α, β)` (`DualPair L R`: `c = p.coev : I → R ⊗ L`, `e = p.ev : L ⊗ R → I`,
`β = p.cuspR.hom : U_R ⇒ g`), with `g := triangleOneCell c e = l•_R ⊙ (c ⊗ R) ⊙ a_{R,L,R} ⊙ (R ⊗ e) ⊙ r_R`
(the node's `g = S ⊙ E₁` with `S := c ⊗ R`, `E₁ := R ⊗ e`, the casts `l•_R`, `a`, `r_R` written). Composition is
diagrammatic (`f ≫ g` is "`f` then `g`"); `X ⊗ k` is `𝟙 X ⊗ₘ k`, `f ⊗ Y` is `f ⊗ₘ 𝟙 Y`; for a 2-cell `φ`,
`X ⊗ φ` is `(tensorFun B).map₂ (𝟙 (𝟙 X) ×ₘ φ)`.

## The casts

In a Gray monoid the structural 1-cells are casts and `⊗` is associative and unital on 0-cells only up to the
equalities `tensorObj_assoc`, `unit_tensorObj`, `tensorObj_unit`; so the node's words, in which "the casts
between 1-cells equal by (GM0) are not written", carry here the `eqToHom`s of three 0-cell equalities
(`rlr_eq_rl_ir`, `rl_rlr_eq_r_lr_lr`, `r_ii_eq_r_i`) between the atoms, and the identifications "by (GM0)" are
the 1-cell equalities `triangleOneCell_eq_psiIn` (`g = (S ⊙ U_{RLR}) ⊙ E₁`), `psiG_eq_psiSplit`
(`RL ⊗ g = (RL ⊗ c ⊗ R) ⊙ (RLR ⊗ e)` inside the word) and `comp_eq_unitTensor_comp` (`g ⊙ g = (I ⊗ g) ⊙ S ⊙ …`,
the node's `a°`), whose `eqToHom`s appear in the statement. The words: `psiIn = (S ⊙ U_{RLR}) ⊙ E₁`,
`psiG = S ⊙ (RL ⊗ g) ⊙ E₁`, `psiSplit = S ⊙ (RL ⊗ c ⊗ R) ⊙ R ⊗ ((LR ⊗ e) ⊙ (e ⊗ I))` (`(RLR ⊗ e) ⊙ E₁` by (GM0),
the source of `(R ⊗ Σ_{e,e})⁻¹`), `zWord = S ⊙ (RL ⊗ c ⊗ R) ⊙ R ⊗ ((e ⊗ LR) ⊙ (I ⊗ e))` (the node's
`Z = S ⊙ (RL ⊗ c ⊗ R) ⊙ (R ⊗ e ⊗ LR) ⊙ E₁`). The cells: `betaCell = S ◁ ((RL ⊗ β) ▷ E₁)`,
`sigmaCell = S ◁ ((RL ⊗ c ⊗ R) ◁ (R ⊗ Σ_{e,e})⁻¹)` with `Σ_{e,e} = p.evInterchange` (the `Σ_{e,e}` of
`lem_gray_swallowtail_form`), `kR` the node's `K_R`. Statement shapes are provisional until the prover of
`pstragowski_thm_strictification_gray_case` fixes them (`coord/ledger.md`).
-/

universe w v u

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

namespace Cattrace.MonoidalBicategory.DualPair

variable {B : Type u} [Bicategory.{w, v} B] [MonoidalBicategory B] [IsGrayMonoid B]
variable {L R : B} (p : DualPair L R)

omit [IsGrayMonoid B] in
/-- `g = triangleOneCell c e` is the word `l•_R ⊙ (c ⊗ R) ⊙ a ⊙ (R ⊗ e) ⊙ r_R`, by definition. -/
theorem triangleOneCell_eq_word :
    triangleOneCell p.coev p.ev =
      lunitInv R ≫ (p.coev ⊗ₘ 𝟙 R) ≫ assoc R L R ≫ (𝟙 R ⊗ₘ p.ev) ≫ runit R := rfl

/-! ### The three 0-cell equalities behind the unwritten casts -/

/-- `(R ⊗ L) ⊗ R = (R ⊗ L) ⊗ (I ⊗ R)`: the target of `S = c ⊗ R` meets the source of `RL ⊗ c ⊗ R`. -/
theorem rlr_eq_rl_ir : (R ⊗ L) ⊗ R = (R ⊗ L) ⊗ (unitObj B ⊗ R) := by rw [unit_tensorObj]

/-- `(R ⊗ L) ⊗ ((R ⊗ L) ⊗ R) = R ⊗ ((L ⊗ R) ⊗ (L ⊗ R))`: the target of `RL ⊗ c ⊗ R` meets the source of
`R ⊗ Σ_{e,e}`. -/
theorem rl_rlr_eq_r_lr_lr : (R ⊗ L) ⊗ ((R ⊗ L) ⊗ R) = R ⊗ ((L ⊗ R) ⊗ (L ⊗ R)) := by
  rw [tensorObj_assoc R L, tensorObj_assoc R L R, tensorObj_assoc L R]

/-- `R ⊗ (I ⊗ I) = R ⊗ I`: the target of `R ⊗ Σ_{e,e}` meets `r_R`. -/
theorem r_ii_eq_r_i : R ⊗ (unitObj B ⊗ unitObj B) = R ⊗ unitObj B := by rw [unit_tensorObj]

/-! ### The words -/

/-- `S := c ⊗ R`. -/
abbrev sWord : unitObj B ⊗ R ⟶ (R ⊗ L) ⊗ R := p.coev ⊗ₘ 𝟙 R

/-- `E₁ := R ⊗ e`. -/
abbrev eOne : R ⊗ (L ⊗ R) ⟶ R ⊗ unitObj B := 𝟙 R ⊗ₘ p.ev

/-- The tail `a ⊙ E₁ ⊙ r_R` of `g` after `S`. -/
abbrev tailWord : (R ⊗ L) ⊗ R ⟶ R := assoc R L R ≫ (eOne p ≫ runit R)

/-- `RL ⊗ c ⊗ R`. -/
abbrev aWord : (R ⊗ L) ⊗ (unitObj B ⊗ R) ⟶ (R ⊗ L) ⊗ ((R ⊗ L) ⊗ R) := 𝟙 (R ⊗ L) ⊗ₘ (p.coev ⊗ₘ 𝟙 R)

/-- `(S ⊙ U_{RLR}) ⊙ E₁`, the source of (★'). -/
abbrev psiIn : R ⟶ R := lunitInv R ≫ (sWord p ≫ ((𝟙 (R ⊗ L) ⊗ₘ 𝟙 R) ≫ tailWord p))

/-- `S ⊙ (RL ⊗ g) ⊙ E₁`, after `RL ⊗ β`. -/
abbrev psiG : R ⟶ R :=
  lunitInv R ≫ (sWord p ≫ ((𝟙 (R ⊗ L) ⊗ₘ triangleOneCell p.coev p.ev) ≫ tailWord p))

/-- `S ⊙ (RL ⊗ c ⊗ R) ⊙ (RLR ⊗ e) ⊙ E₁`, the same word split by (GM0): the source of `(R ⊗ Σ_{e,e})⁻¹`. -/
abbrev psiSplit : R ⟶ R :=
  lunitInv R ≫ (sWord p ≫ (eqToHom (rlr_eq_rl_ir (L := L) (R := R)) ≫ (aWord p ≫
    (eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)) ≫
      ((𝟙 R ⊗ₘ ((𝟙 (L ⊗ R) ⊗ₘ p.ev) ≫ (p.ev ⊗ₘ 𝟙 (unitObj B)))) ≫
        (eqToHom (r_ii_eq_r_i (R := R)) ≫ runit R))))))

/-- `Z = S ⊙ (RL ⊗ c ⊗ R) ⊙ (R ⊗ e ⊗ LR) ⊙ E₁`, the target of (★'). -/
abbrev zWord : R ⟶ R :=
  lunitInv R ≫ (sWord p ≫ (eqToHom (rlr_eq_rl_ir (L := L) (R := R)) ≫ (aWord p ≫
    (eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)) ≫
      ((𝟙 R ⊗ₘ ((p.ev ⊗ₘ 𝟙 (L ⊗ R)) ≫ (𝟙 (unitObj B) ⊗ₘ p.ev))) ≫
        (eqToHom (r_ii_eq_r_i (R := R)) ≫ runit R))))))

/-! ### The identifications "by (GM0)" -/

/-- `g = (S ⊙ U_{RLR}) ⊙ E₁`. -/
theorem triangleOneCell_eq_psiIn : triangleOneCell p.coev p.ev = psiIn p := by
  simp only [psiIn, tailWord, sWord, eOne, id_tensorHom_id, Category.id_comp, triangleOneCell_eq_word]

/-- `g ⊙ g = l•_R ⊙ (I ⊗ g) ⊙ S ⊙ a ⊙ E₁ ⊙ r_R`: the node's `a°` before `Σ_{c,g}⁻¹ ▷ E₁` (a cast). -/
theorem comp_eq_unitTensor_comp :
    triangleOneCell p.coev p.ev ≫ triangleOneCell p.coev p.ev =
      lunitInv R ≫ (((𝟙 (unitObj B) ⊗ₘ triangleOneCell p.coev p.ev) ≫ sWord p) ≫ tailWord p) := by
  nth_rw 2 [triangleOneCell_eq_word]
  rw [id_tensorHom, lunitInv_eqToHom]
  simp only [tailWord, sWord, eOne, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- `L ⊗ (R ⊗ e) = (L ⊗ R) ⊗ e` up to the associativity casts. -/
theorem id_tensorHom_id_tensorHom_eq (X Y : B) {Z W : B} (f : Z ⟶ W) :
    𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ f) =
      eqToHom (tensorObj_assoc X Y Z).symm ≫ (𝟙 (X ⊗ Y) ⊗ₘ f) ≫ eqToHom (tensorObj_assoc X Y W) := by
  rw [← id_tensorHom_id X Y, tensorHom_assoc]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]

/-- `S ⊙ (RL ⊗ g) ⊙ E₁ = S ⊙ (RL ⊗ c ⊗ R) ⊙ (RLR ⊗ e) ⊙ E₁`: the split of `RL ⊗ g` by (GM0). -/
theorem psiG_eq_psiSplit : psiG p = psiSplit p := by
  simp only [psiG, psiSplit, tailWord, aWord, sWord, eOne, triangleOneCell_eq_word, id_tensorHom_comp,
    tensorHom_id, lunitInv_eqToHom, assoc_eqToHom, runit_eqToHom, id_tensorHom_eqToHom]
  rw [← id_tensorHom_id R L]
  simp only [tensorHom_assoc]
  rw [id_tensorHom_id_tensorHom_eq L R p.ev]
  simp only [id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-! ### The cells -/

/-- `S ◁ ((RL ⊗ β) ▷ E₁) : (S ⊙ U_{RLR}) ⊙ E₁ ⇒ S ⊙ (RL ⊗ g) ⊙ E₁`, the first factor of the right side of (★'). -/
def betaCell : psiIn p ⟶ psiG p :=
  lunitInv R ◁ (sWord p ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (R ⊗ L)) ×ₘ p.cuspR.hom) ▷ tailWord p))

/-- `S ◁ ((RL ⊗ c ⊗ R) ◁ (R ⊗ Σ_{e,e})⁻¹) : psiSplit ⇒ Z`, the second factor of the right side of (★'), with
`Σ_{e,e} = p.evInterchange` and the casts of the three 0-cell equalities written. -/
def sigmaCell : psiSplit p ⟶ zWord p :=
  lunitInv R ◁ (sWord p ◁ (eqToHom (rlr_eq_rl_ir (L := L) (R := R)) ◁ (aWord p ◁
    (eqToHom (rl_rlr_eq_r_lr_lr (L := L) (R := R)) ◁
      ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ p.evInterchange.inv) ▷
        (eqToHom (r_ii_eq_r_i (R := R)) ≫ runit R))))))

/-- `Σ_{c,g} : S ⊙ (RL ⊗ g) ≅ (I ⊗ g) ⊙ S` (Pstrągowski's `Σ_{c,(Re)(cR)}`): the interchanger at `f = c`, `k = g`. -/
abbrev sigmaCG := interchanger p.coev (triangleOneCell p.coev p.ev)

/-- `K_R := a° ; (Σ_{c,g}⁻¹ ▷ E₁) ; (S ◁ ((RL ⊗ c ⊗ R) ◁ (R ⊗ Σ_{e,e})⁻¹)) : g ⊙ g ⇒ Z` (the node's definition; step 5
of `pstragowski_thm_strictification_gray_case`, used by `lem_gray_swallowtail_coherence_cells`). The node's `a°`
is here the cast `comp_eq_unitTensor_comp` (`g ⊙ g = l•_R ⊙ (I ⊗ g) ⊙ S ⊙ a ⊙ E₁ ⊙ r_R`) followed, after
`Σ_{c,g}⁻¹ ▷ E₁`, by the associator of `B` and the (GM0) cast `psiG_eq_psiSplit`. -/
def kR : triangleOneCell p.coev p.ev ≫ triangleOneCell p.coev p.ev ⟶ zWord p :=
  eqToHom (comp_eq_unitTensor_comp p) ≫
    lunitInv R ◁ ((sigmaCG p).inv ▷ tailWord p) ≫
    lunitInv R ◁ (α_ (sWord p) (𝟙 (R ⊗ L) ⊗ₘ triangleOneCell p.coev p.ev) (tailWord p)).hom ≫
    eqToHom (psiG_eq_psiSplit p) ≫ sigmaCell p

/-! ### Cast lemmas for the proof of the right side

General: whiskering a cast is a cast, and whiskering by equal 1-cells agree up to casts; equal pseudofunctors
into a 2-category agree on 2-cells up to the casts along `obj_congr`. -/

section General
variable {C : Type u} [Bicategory.{w, v} C]

/-- `eqToHom p ▷ h` is a cast. -/
theorem eqToHom_whiskerRight' {a b c : C} {f f' : a ⟶ b} (p : f = f') (h : b ⟶ c) :
    eqToHom p ▷ h = eqToHom (congrArg (· ≫ h) p) := by subst p; simp

/-- `f ◁ eqToHom p` is a cast. -/
theorem whiskerLeft_eqToHom' {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (p : g = g') :
    f ◁ eqToHom p = eqToHom (congrArg (f ≫ ·) p) := by subst p; simp

/-- Whiskering on the right by equal 1-cells agrees up to casts. -/
theorem whiskerRight_congr' {a b c : C} {f f' : a ⟶ b} (η : f ⟶ f') {h h' : b ⟶ c} (p : h = h') :
    η ▷ h = eqToHom (congrArg (f ≫ ·) p) ≫ η ▷ h' ≫ eqToHom (congrArg (f' ≫ ·) p).symm := by
  subst p; simp

/-- Whiskering on the left by equal 1-cells agrees up to casts. -/
theorem whiskerLeft_congr' {a b c : C} {f f' : a ⟶ b} (p : f = f') {g g' : b ⟶ c} (η : g ⟶ g') :
    f ◁ η = eqToHom (congrArg (· ≫ g) p) ≫ f' ◁ η ≫ eqToHom (congrArg (· ≫ g') p).symm := by
  subst p; simp

end General

section PseudofunctorCongr
variable {J : Type u} [Bicategory.{w, v} J] {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- Equal pseudofunctors into a 2-category have equal values on 2-cells, once both are brought into the same
hom-category by the casts along `Pseudofunctor.obj_congr` (the 2-cell analogue of `Pseudofunctor.map_congr`). -/
theorem map₂_congr_conj {F G : CategoryTheory.Pseudofunctor J C} (h : F = G) {X Y : J} {f f' : X ⟶ Y}
    (η : f ⟶ f')
    (r₁ : eqToHom (Pseudofunctor.obj_congr h X).symm ≫ (F.map f ≫ eqToHom (Pseudofunctor.obj_congr h Y)) =
      G.map f)
    (r₂ : eqToHom (Pseudofunctor.obj_congr h X).symm ≫ (F.map f' ≫ eqToHom (Pseudofunctor.obj_congr h Y)) =
      G.map f') :
    eqToHom (Pseudofunctor.obj_congr h X).symm ◁ (F.map₂ η ▷ eqToHom (Pseudofunctor.obj_congr h Y)) =
      eqToHom r₁ ≫ G.map₂ η ≫ eqToHom r₂.symm := by
  subst h
  simp [id_whiskerLeft, whiskerRight_id, Bicategory.Strict.leftUnitor_eqToIso,
    Bicategory.Strict.rightUnitor_eqToIso]

end PseudofunctorCongr

/-- `I ⊗ β = β` (GM0), as an equation between 2-cells of `B(X, Y)` after the casts `l•_X`, `l_Y`:
`map₂_congr_conj` at `leftUnitSource_eq`. -/
theorem unit_map₂_conj {X Y : B} {k k' : X ⟶ Y} (β : k ⟶ k')
    (r₁ : eqToHom (unit_tensorObj X).symm ≫ ((𝟙 (unitObj B) ⊗ₘ k) ≫ eqToHom (unit_tensorObj Y)) = k)
    (r₂ : eqToHom (unit_tensorObj X).symm ≫ ((𝟙 (unitObj B) ⊗ₘ k') ≫ eqToHom (unit_tensorObj Y)) = k') :
    eqToHom (unit_tensorObj X).symm ◁ ((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ β) ▷
        eqToHom (unit_tensorObj Y)) =
      eqToHom r₁ ≫ β ≫ eqToHom r₂.symm :=
  map₂_congr_conj IsGrayMonoid.leftUnitSource_eq β r₁ r₂

/-- `S ⊙ U_{RLR} = U_{IR} ⊙ S` (the casts of GM0), the proof GM3 needs for `Σ_{c,U_R}`. -/
theorem sWord_comp_id_eq : (p.coev ⊗ₘ 𝟙 R) ≫ (𝟙 (R ⊗ L) ⊗ₘ 𝟙 R) = (𝟙 (unitObj B) ⊗ₘ 𝟙 R) ≫ (p.coev ⊗ₘ 𝟙 R) := by
  simp only [id_tensorHom_id, Bicategory.Strict.comp_id, Bicategory.Strict.id_comp]

theorem sWord_whiskerLeft_beta :
    sWord p ◁ (tensorFun B).map₂ (𝟙 (𝟙 (R ⊗ L)) ×ₘ p.cuspR.hom) =
      (eqToHom (sWord_comp_id_eq p) ≫
        (tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ p.cuspR.hom) ▷ sWord p) ≫ (sigmaCG p).inv := by
  rw [Iso.eq_comp_inv, interchanger_naturality_right p.coev p.cuspR.hom,
    interchanger_id_right_hom p.coev R (sWord_comp_id_eq p)]

/-- `l•_R ⊙ S ⊙ T = g` (the cast `l•_R` written as `eqToHom`). -/
theorem cast_sWord_tail_eq :
    (eqToHom (unit_tensorObj R).symm ≫ sWord p) ≫ tailWord p = triangleOneCell p.coev p.ev := by
  rw [triangleOneCell_eq_word, lunitInv_eqToHom]
  simp only [tailWord, sWord, eOne, Category.assoc]

theorem unitBlock_beta_gen {X P : B} (W : unitObj B ⊗ X ⟶ P) (T : P ⟶ X) {k : X ⟶ X} (β : 𝟙 X ⟶ k)
    (hk : (eqToHom (unit_tensorObj X).symm ≫ W) ≫ T = k)
    (q₁ : lunitInv X ≫ (((𝟙 (unitObj B) ⊗ₘ 𝟙 X) ≫ W) ≫ T) = 𝟙 X ≫ k)
    (q₂ : k ≫ k = lunitInv X ≫ (((𝟙 (unitObj B) ⊗ₘ k) ≫ W) ≫ T)) :
    lunitInv X ◁ (((tensorFun B).map₂ (𝟙 (𝟙 (unitObj B)) ×ₘ β) ▷ W) ▷ T) =
      eqToHom q₁ ≫ β ▷ k ≫ eqToHom q₂ := by
  have hW : W = eqToHom (unit_tensorObj X) ≫ (eqToHom (unit_tensorObj X).symm ≫ W) := by simp
  rw [whiskerRight_congr' _ hW,
    whiskerRight_comp _ (eqToHom (unit_tensorObj X)) (eqToHom (unit_tensorObj X).symm ≫ W),
    whiskerLeft_congr' (lunitInv_eqToHom X)]
  simp only [comp_whiskerRight, Category.assoc, eqToHom_whiskerRight', Bicategory.whiskerLeft_comp,
    whiskerLeft_eqToHom', Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_trans_assoc]
  have r₁ : eqToHom (unit_tensorObj X).symm ≫ ((𝟙 (unitObj B) ⊗ₘ 𝟙 X) ≫ eqToHom (unit_tensorObj X)) = 𝟙 X := by
    simp [id_tensorHom_id]
  have r₂ : eqToHom (unit_tensorObj X).symm ≫ ((𝟙 (unitObj B) ⊗ₘ k) ≫ eqToHom (unit_tensorObj X)) = k := by
    rw [id_tensorHom]; simp
  rw [whisker_assoc_symm, whisker_assoc_symm, unit_map₂_conj β r₁ r₂]
  simp only [comp_whiskerRight, Category.assoc, eqToHom_whiskerRight', Bicategory.Strict.associator_eqToIso,
    eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc]
  rw [whiskerRight_comp_symm, whiskerRight_congr' β hk]
  simp only [Category.assoc, Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_trans_assoc, eqToHom_trans]

/-- `(S ⊙ U_{RLR}) ⊙ E₁ = U_R ⊙ g`: the source of the right side of (★') is `g`, with `l_g⁻¹`'s cast. -/
theorem psiIn_eq_id_comp :
    lunitInv R ≫ (((𝟙 (unitObj B) ⊗ₘ 𝟙 R) ≫ sWord p) ≫ tailWord p) = 𝟙 R ≫ triangleOneCell p.coev p.ev := by
  rw [triangleOneCell_eq_word, Bicategory.Strict.id_comp]
  simp only [id_tensorHom_id, Bicategory.Strict.id_comp, sWord, tailWord, eOne]

/-- **The right side of (★') equals `l_g⁻¹ ; (β ▷ g) ; K_R`** (DAG node `lem_gray_swallowtail_right_side`; Pstrągowski
lines 1050-1100, "then using the naturality of the interchanger exactly like we did during the manipulation of
the left hand side"): `[S ◁ ((RL ⊗ β) ▷ E₁)] ; [S ◁ ((RL ⊗ c ⊗ R) ◁ (R ⊗ Σ_{e,e})⁻¹)] = l_g⁻¹ ; (β ▷ g) ; K_R` as 2-cells
`g = (S ⊙ U_{RLR}) ⊙ E₁ ⇒ Z`, the (GM0) casts written as `eqToHom`s.

**Proof** (the node's six steps). (1) (GM1 (ii), `interchanger_naturality_right` at `f = c`, `β : U_R ⇒ g`):
`(S ◁ (RL ⊗ β)) ; Σ_{c,g} = Σ_{c,U_R} ; ((I ⊗ β) ▷ S)`, with `I ⊗ β = β` and `RL ⊗ U_R = U_{RLR}` by (GM0)
(`id_tensorHom`, `id_tensorHom_id`). (2) (GM3, `interchanger_id_right_hom`): `Σ_{c,U_R} : S ⊙ U_{RLR} ⇒ U_R ⊙ S` is a
cast. (3) `Σ_{c,g}` is invertible: `S ◁ (RL ⊗ β) = Σ_{c,U_R} ; (β ▷ S) ; Σ_{c,g}⁻¹`. (4) Whisker with `− ▷ E₁` and
rebracket (`whisker_assoc`, `comp_whiskerRight`): `S ◁ ((RL ⊗ β) ▷ E₁) = a°⁻¹ ; (Σ_{c,U_R} ▷ E₁) ; ((β ▷ S) ▷ E₁) ;
(Σ_{c,g}⁻¹ ▷ E₁) ; a°`. (5) The prefix `a°⁻¹ ; (Σ_{c,U_R} ▷ E₁)`, a composite of casts, associators and unitors of the
2-category from `g` to `U_R ⊙ g`, is `l_g⁻¹` (`eqToHom_trans`, `Strict.leftUnitor_eqToIso`), and
`(β ▷ S) ▷ E₁ = β ▷ g` up to the associators (`whiskerRight_comp`). (6) Hence the right side of (★') is
`l_g⁻¹ ; (β ▷ g) ; [a° ; (Σ_{c,g}⁻¹ ▷ E₁)] ; [S ◁ ((RL ⊗ c ⊗ R) ◁ (R ⊗ Σ_{e,e})⁻¹)] = l_g⁻¹ ; (β ▷ g) ; K_R`, the second
factor being unchanged and `K_R` the bracket by definition. -/
theorem rightSide_eq_leftUnitorInv_cuspR_kR :
    eqToHom (triangleOneCell_eq_psiIn p) ≫ betaCell p ≫ eqToHom (psiG_eq_psiSplit p) ≫ sigmaCell p =
      (λ_ (triangleOneCell p.coev p.ev)).inv ≫ p.cuspR.hom ▷ triangleOneCell p.coev p.ev ≫ kR p := by
  -- Step 4: unfold `K_R` and `S ◁ ((RL ⊗ β) ▷ E₁)`, rebracket (`whisker_assoc`), substitute steps 1-3.
  simp only [kR, betaCell]
  rw [whisker_assoc_symm (sWord p) _ (tailWord p), sWord_whiskerLeft_beta]
  simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  -- The associators and unitors of the 2-category and the whiskered casts are casts.
  simp only [Bicategory.Strict.associator_eqToIso, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, eqToHom_whiskerRight', whiskerLeft_eqToHom', eqToHom_trans_assoc]
  -- Step 5: the `β`-block is `l_g⁻¹ ; (β ▷ g) ; a°`; step 6: the casts compose.
  rw [unitBlock_beta_gen (sWord p) (tailWord p) p.cuspR.hom (cast_sWord_tail_eq p) (psiIn_eq_id_comp p)
    (comp_eq_unitTensor_comp p)]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-! ### Shared definitions for the five swallowtail children of `pstragowski_thm_strictification_gray_case`

The common target `Z`, the right side `starE` of (★') (the (E)-side through `Ψ`), and the common cell `X` of the
parent's steps 2 and 4, `X := (S ◁ (R ⊗ α ⊗ R)) ▷ E₁ : (S ⊙ U_{RLR}) ⊙ E₁ ⇒ Z` with `α = p.cuspL.hom : U_L ⇒ g'`,
`g' = triangleOneCellDual c e = r•_L ⊙ (L ⊗ c) ⊙ a• ⊙ (e ⊗ L) ⊙ l_L`, read as `(R ⊗ α) ⊗ R` (the form of
`lem_gray_swallowtail_coev_through_phi`, `Φ(c ◁ (R ⊗ α))`; `lem_gray_swallowtail_ev_through_psi` identifies
`Ψ((α ⊗ R) ▷ e)` with it). Its target `S ⊙ (R ⊗ g' ⊗ R) ⊙ E₁` is `Z` by (GM0): `xWord_eq_zWord`. -/

/-- The common target word `Z = S ⊙ (RL ⊗ c ⊗ R) ⊙ (R ⊗ e ⊗ LR) ⊙ E₁`. -/
abbrev Z : R ⟶ R := zWord p

/-- `U_{RLR}` written `(U_R ⊗ U_L) ⊗ U_R` (a (GM0) cast). -/
theorem uRLR_eq : (𝟙 (R ⊗ L) ⊗ₘ 𝟙 R : (R ⊗ L) ⊗ R ⟶ (R ⊗ L) ⊗ R) = (𝟙 R ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R := by
  rw [id_tensorHom_id R L]

omit [IsGrayMonoid B] in
/-- `g' = triangleOneCellDual c e` is the word `r•_L ⊙ (L ⊗ c) ⊙ a• ⊙ (e ⊗ L) ⊙ l_L`, by definition. -/
theorem triangleOneCellDual_eq_word :
    triangleOneCellDual p.coev p.ev =
      runitInv L ≫ (𝟙 L ⊗ₘ p.coev) ≫ assocInv L R L ≫ (p.ev ⊗ₘ 𝟙 L) ≫ lunit L := rfl

/-- `(R ⊗ α) ⊗ R : (U_R ⊗ U_L) ⊗ U_R ⇒ (R ⊗ g') ⊗ R`. -/
abbrev alphaRR : (𝟙 R ⊗ₘ 𝟙 L) ⊗ₘ 𝟙 R ⟶ (𝟙 R ⊗ₘ triangleOneCellDual p.coev p.ev) ⊗ₘ 𝟙 R :=
  (tensorFun B).map₂ ((tensorFun B).map₂ (𝟙 (𝟙 R) ×ₘ p.cuspL.hom) ×ₘ 𝟙 (𝟙 R))

/-- `S ⊙ (R ⊗ g' ⊗ R) ⊙ E₁`, the word after `X`'s cell. -/
abbrev xWord : R ⟶ R :=
  lunitInv R ≫ (sWord p ≫ (((𝟙 R ⊗ₘ triangleOneCellDual p.coev p.ev) ⊗ₘ 𝟙 R) ≫ tailWord p))

/-- `S ⊙ (R ⊗ g' ⊗ R) ⊙ E₁ = Z`: `R ⊗ g' ⊗ R = (RL ⊗ c ⊗ R) ⊙ (R ⊗ e ⊗ LR)` by (GM0). -/
theorem xWord_eq_zWord : xWord p = zWord p := by
  simp only [xWord, zWord, tailWord, aWord, sWord, eOne, triangleOneCellDual_eq_word, id_tensorHom_comp,
    comp_tensorHom_id, id_tensorHom, runitInv_eqToHom, assocInv_eqToHom, lunit_eqToHom, lunitInv_eqToHom,
    assoc_eqToHom, runit_eqToHom, id_tensorHom_eqToHom, eqToHom_tensorHom_id]
  rw [← id_tensorHom_id R L, ← id_tensorHom_id L R]
  simp only [tensorHom_assoc, id_tensorHom_comp, id_tensorHom_eqToHom, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc]

/-- The common cell `X := (S ◁ (R ⊗ α ⊗ R)) ▷ E₁ : g = (S ⊙ U_{RLR}) ⊙ E₁ ⇒ Z` of the parent's steps 2 and 4
(the right side of (★), the left side of (★')), with the (GM0) casts written. -/
def X : triangleOneCell p.coev p.ev ⟶ Z p :=
  eqToHom (triangleOneCell_eq_psiIn p) ≫
    lunitInv R ◁ (sWord p ◁ ((eqToHom (uRLR_eq (L := L) (R := R)) ≫ alphaRR p) ▷ tailWord p)) ≫
    eqToHom (xWord_eq_zWord p)

/-- The right side of (★'), `Ψ` applied to the (E)-right side: `[S ◁ ((RL ⊗ β) ▷ E₁)] ; [S ◁ ((RL ⊗ c ⊗ R) ◁
(R ⊗ Σ_{e,e})⁻¹)] : g ⇒ Z` (with the casts). -/
def starE : triangleOneCell p.coev p.ev ⟶ Z p :=
  eqToHom (triangleOneCell_eq_psiIn p) ≫ betaCell p ≫ eqToHom (psiG_eq_psiSplit p) ≫ sigmaCell p

/-- The node's claim in hub form: `starE = l_g⁻¹ ; (β ▷ g) ; K_R` (`rightSide_eq_leftUnitorInv_cuspR_kR`). -/
theorem starE_eq_rightSide :
    starE p = (λ_ (triangleOneCell p.coev p.ev)).inv ≫ p.cuspR.hom ▷ triangleOneCell p.coev p.ev ≫ kR p :=
  rightSide_eq_leftUnitorInv_cuspR_kR p

end Cattrace.MonoidalBicategory.DualPair
