import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.FusedSplit
import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.NestDissolve
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Unit
import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex25Lift
import Cattrace.Bicategory.Monoidal.SlotUnitForms.UnnestTower

/-!
# The core-instance encoding kit, layer W (module 4x): unbundling a fused brick (row (ii))

A core lands the Σ brick of a FUSED letter as one cell `(wrapIso Wl (blockInterchange (u ≫ v) k)).hom` (the block of several events
passes the mover `k` in one cell), whereas the route passes one event at a time. **Row (ii)** rewrites the landed cell, inside its frame
`P ◁ ((α_ _ _ Q).inv ≫ (θ ▷ Q) ≫ (α_ _ _ Q).hom)`, as the vertical composite of the frames of the two factors' bricks, with one explicit cast
`eqToHom (unbundle_mid_eq …)` (a reassociation of 1-cells) between them: `unbundle_fst_hom/_inv` for a fused FIRST argument `u ≫ v`
(`.hom`: `u` is passed first; `.inv`: `v` first), `unbundle_snd_hom/_inv` for a fused SECOND argument `g₁ ≫ g₂` (`.hom`: `g₂` first;
`.inv`: `g₁` first). Iterating along the fused text's association unbundles a block of `n` letters into `n` single-event frames and
`n - 1` casts; every frame is then an engine instance (`sigmaBrick_hom_heq`/`_inv_heq` and the per-kind lemmas) and the casts are stripped
(`HEqCell.strip_cast_left`).

The nest rows behind it: `wrapHom_comp`, `wrapIso_trans`, the composite-level congruence `wrapIso_cell_congr` (the boundaries of the brick
change factorization under a split, so `wrapIso_hom_cell_congr`'s factor-wise hypotheses do not fit), `wrapIso_whiskerRight_cell`,
`wrapIso_whiskerLeft_cell`, `wrapIso_isCast`. The frame rows: `HEqCell.sandwich_congr` (the frame is a congruence in the brick, the prefix
and the suffix), `heq_sandwich_of_cell` (a landed brick whose boundaries are not composites, whiskered without `α_` — `unitBlockMerge`'s
`f ⊗ₘ g`), `heq_sandwich_of_whiskerLeft_cell` (the same with a 1-cell whiskered inside the brick, which joins the prefix — `braidNat`'s
`braid X Y ◁ Σ`). Node `lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### The nest rows -/

/-- `wrapHom` preserves composition (`id_tensorHom_comp` layer by layer). -/
theorem wrapHom_comp (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {Y Z W : B} (f : Y ⟶ Z) (g : Z ⟶ W),
    wrapHom obj Wl (f ≫ g) = wrapHom obj Wl f ≫ wrapHom obj Wl g
  | [], _, _, _, _, _ => rfl
  | w :: Wl, _, _, _, f, g => by
    show 𝟙 (obj w) ⊗ₘ wrapHom obj Wl (f ≫ g) = (𝟙 (obj w) ⊗ₘ wrapHom obj Wl f) ≫ (𝟙 (obj w) ⊗ₘ wrapHom obj Wl g)
    rw [wrapHom_comp obj Wl f g, id_tensorHom_comp]

/-- The nest of a vertical composite of bricks is the vertical composite of the nests (`tlComp₂₂_trans` layer by layer). -/
theorem wrapIso_trans (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {Y Z Z' Z'' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'}
    {b' : Z' ⟶ W} {a'' : Y ⟶ Z''} {b'' : Z'' ⟶ W} (h₁ : a ≫ b ≅ a' ≫ b') (h₂ : a' ≫ b' ≅ a'' ≫ b''),
    wrapIso obj Wl (h₁ ≪≫ h₂) = wrapIso obj Wl h₁ ≪≫ wrapIso obj Wl h₂
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | w :: Wl, _, _, _, _, _, _, _, _, _, _, _, h₁, h₂ => by
    show tlComp₂₂ (obj w) (wrapIso obj Wl (h₁ ≪≫ h₂)) = tlComp₂₂ (obj w) (wrapIso obj Wl h₁) ≪≫ tlComp₂₂ (obj w) (wrapIso obj Wl h₂)
    rw [wrapIso_trans obj Wl h₁ h₂, tlComp₂₂_trans]

/-- `tlWhisk x` on isomorphisms of 1-cells is a congruence under `HEq` of the boundaries and the homs. -/
theorem heq_tlWhisk_hom (x : B) {Y W Y₀ W₀ : B} (hY : Y = Y₀) (hW : W = W₀) {u v : Y ⟶ W} {u₀ v₀ : Y₀ ⟶ W₀}
    (hu : HEq u u₀) (hv : HEq v v₀) {σ : u ≅ v} {e : u₀ ≅ v₀} (h : HEq σ.hom e.hom) :
    HEq (tlWhisk x σ).hom (tlWhisk x e).hom := by
  subst hY hW; cases eq_of_heq hu; cases eq_of_heq hv; cases Iso.ext (eq_of_heq h); rfl

/-- The layer `tlWhisk x` is a congruence under `HEqCell` of the bricks' homs (composite-level boundaries). -/
theorem tlWhisk_cell_congr (x : B) {Y Z Z' W Y₀ Z₀ Z₀' W₀ : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    {a₀ : Y₀ ⟶ Z₀} {b₀ : Z₀ ⟶ W₀} {a₀' : Y₀ ⟶ Z₀'} {b₀' : Z₀' ⟶ W₀} {σ : a ≫ b ≅ a' ≫ b'} {e : a₀ ≫ b₀ ≅ a₀' ≫ b₀'}
    (h : HEqCell σ.hom e.hom) : HEqCell (tlWhisk x σ).hom (tlWhisk x e).hom :=
  ⟨congrArg (x ⊗ ·) h.hA, congrArg (x ⊗ ·) h.hB, heq_id_tensorHom_congr x h.hA h.hB h.hu, heq_id_tensorHom_congr x h.hA h.hB h.hv,
    heq_tlWhisk_hom x h.hA h.hB h.hu h.hv h.hθ⟩

/-- **The nest is a congruence under `HEqCell` of the bricks' homs** at the level of the composite boundaries (a split brick changes
the factorization of its boundaries; `wrapIso_hom_cell_congr` asks for factor-wise `HEq`s, this row does not). -/
theorem wrapIso_cell_congr (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {Y Z Z' W Y₀ Z₀ Z₀' W₀ : B}
    {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} {a₀ : Y₀ ⟶ Z₀} {b₀ : Z₀ ⟶ W₀} {a₀' : Y₀ ⟶ Z₀'} {b₀' : Z₀' ⟶ W₀}
    {σ : a ≫ b ≅ a' ≫ b'} {e : a₀ ≫ b₀ ≅ a₀' ≫ b₀'} (h : HEqCell σ.hom e.hom),
    HEqCell (wrapIso obj Wl σ).hom (wrapIso obj Wl e).hom
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h
  | w :: Wl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, σ, e, h =>
    (HEqCell.of_castConj (tlComp₂₂_castConj_tlWhisk (obj w) (wrapIso obj Wl σ))).trans
      ((tlWhisk_cell_congr (obj w) (wrapIso_cell_congr obj Wl h)).trans
        (HEqCell.of_castConj (tlComp₂₂_castConj_tlWhisk (obj w) (wrapIso obj Wl e))).symm)

/-- The same for the inverses. -/
theorem wrapIso_cell_congr_inv (obj : Strand m → B) (Wl : List (Strand m)) {Y Z Z' W Y₀ Z₀ Z₀' W₀ : B}
    {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W} {a₀ : Y₀ ⟶ Z₀} {b₀ : Z₀ ⟶ W₀} {a₀' : Y₀ ⟶ Z₀'} {b₀' : Z₀' ⟶ W₀}
    {σ : a ≫ b ≅ a' ≫ b'} {e : a₀ ≫ b₀ ≅ a₀' ≫ b₀'} (h : HEqCell σ.inv e.inv) :
    HEqCell (wrapIso obj Wl σ).inv (wrapIso obj Wl e).inv :=
  HEqCell.iso_inv (σ := wrapIso obj Wl σ) (τ := wrapIso obj Wl e)
    (wrapIso_cell_congr obj Wl (σ := σ) (e := e) (HEqCell.iso_inv (σ := σ.symm) (τ := e.symm) h))

/-- The nest of a right-whiskered brick: the nested brick whiskered right by the nested 1-cell (homs). -/
theorem wrapIso_whiskerRight_cell (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {Y Z Z' W V : B} {a : Y ⟶ Z} {b : Z ⟶ W}
    {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (σ : a ≫ b ≅ a' ≫ b') (w : W ⟶ V),
    HEqCell (wrapIso obj Wl (whiskerRightIso σ w)).hom ((wrapIso obj Wl σ).hom ▷ wrapHom obj Wl w)
  | [], _, _, _, _, _, _, _, _, _, _, _ => HEqCell.refl _
  | x :: Wl, _, _, _, _, _, _, _, _, _, σ, w =>
    (wrapIso_cell_congr obj [x] (e := whiskerRightIso (wrapIso obj Wl σ) (wrapHom obj Wl w))
        (wrapIso_whiskerRight_cell obj Wl σ w)).trans
      ((HEqCell.of_eq (congrArg Iso.hom (tlComp₂₂_whiskerRight_only (obj x) (wrapIso obj Wl σ) (wrapHom obj Wl w)))).trans
        (HEqCell.whiskerRight rfl HEq.rfl (HEqCell.of_castConj (tlComp₂₂_castConj_tlWhisk (obj x) (wrapIso obj Wl σ))).symm))

/-- The same for the inverses. -/
theorem wrapIso_whiskerRight_cell_inv (obj : Strand m → B) (Wl : List (Strand m)) {Y Z Z' W V : B} {a : Y ⟶ Z} {b : Z ⟶ W}
    {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (σ : a ≫ b ≅ a' ≫ b') (w : W ⟶ V) :
    HEqCell (wrapIso obj Wl (whiskerRightIso σ w)).inv ((wrapIso obj Wl σ).inv ▷ wrapHom obj Wl w) :=
  HEqCell.iso_inv (σ := wrapIso obj Wl (whiskerRightIso σ w)) (τ := whiskerRightIso (wrapIso obj Wl σ) (wrapHom obj Wl w))
    (wrapIso_whiskerRight_cell obj Wl σ w)

/-- The nest of a left-whiskered brick: the nested 1-cell whiskering the nested brick (homs). -/
theorem wrapIso_whiskerLeft_cell (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {T Y Z Z' W : B} (w : T ⟶ Y) {a : Y ⟶ Z} {b : Z ⟶ W}
    {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (σ : a ≫ b ≅ a' ≫ b'),
    HEqCell (wrapIso obj Wl (whiskerLeftIso w σ)).hom (wrapHom obj Wl w ◁ (wrapIso obj Wl σ).hom)
  | [], _, _, _, _, _, _, _, _, _, _, _ => HEqCell.refl _
  | x :: Wl, _, _, _, _, _, w, _, _, _, _, σ =>
    (wrapIso_cell_congr obj [x] (e := whiskerLeftIso (wrapHom obj Wl w) (wrapIso obj Wl σ))
        (wrapIso_whiskerLeft_cell obj Wl w σ)).trans
      ((HEqCell.of_eq (congrArg Iso.hom (tlComp₂₂_whiskerLeftIso (obj x) (wrapHom obj Wl w) (wrapIso obj Wl σ)))).trans
        (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.of_castConj (tlComp₂₂_castConj_tlWhisk (obj x) (wrapIso obj Wl σ))).symm))

/-- The same for the inverses. -/
theorem wrapIso_whiskerLeft_cell_inv (obj : Strand m → B) (Wl : List (Strand m)) {T Y Z Z' W : B} (w : T ⟶ Y) {a : Y ⟶ Z} {b : Z ⟶ W}
    {a' : Y ⟶ Z'} {b' : Z' ⟶ W} (σ : a ≫ b ≅ a' ≫ b') :
    HEqCell (wrapIso obj Wl (whiskerLeftIso w σ)).inv (wrapHom obj Wl w ◁ (wrapIso obj Wl σ).inv) :=
  HEqCell.iso_inv (σ := wrapIso obj Wl (whiskerLeftIso w σ)) (τ := whiskerLeftIso (wrapHom obj Wl w) (wrapIso obj Wl σ))
    (wrapIso_whiskerLeft_cell obj Wl w σ)

/-- The nest of a cast is a cast (the tensorators are casts, `𝟙 x ⊗ −` of a cast is a cast). -/
theorem wrapIso_isCast (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {Y Z Z' W : B} {a : Y ⟶ Z} {b : Z ⟶ W} {a' : Y ⟶ Z'} {b' : Z' ⟶ W}
    {σ : a ≫ b ≅ a' ≫ b'} (h : IsCastIso σ), IsCastIso (wrapIso obj Wl σ)
  | [], _, _, _, _, _, _, _, _, _, h => h
  | w :: Wl, _, _, _, _, _, _, _, _, σ, h => by
    show IsCastIso (tlComp₂₂ (obj w) (wrapIso obj Wl σ))
    unfold tlComp₂₂
    exact (isCast_tensorLeftComp _ _ _).trans
      ((IsCastIso.tensor_map₂_prod (IsCastIso.refl _) (wrapIso_isCast obj Wl h)).trans (isCast_tensorLeftComp _ _ _).symm)

/-! ### The frame rows -/

/-- **The frame is a congruence**: `P ◁ (α⁻¹ ≫ (θ ▷ Q) ≫ α)` under `HEqCell` of the brick and `HEq` of the prefix and the suffix. -/
theorem HEqCell.sandwich_congr {T A A₀ Y Y' A' V Y₀ Y₀' A₀' : B} {P : T ⟶ A} {P₀ : T ⟶ A₀} (hP : HEq P P₀)
    {a : A ⟶ Y} {b : Y ⟶ A'} {a' : A ⟶ Y'} {b' : Y' ⟶ A'} {θ : a ≫ b ⟶ a' ≫ b'}
    {a₀ : A₀ ⟶ Y₀} {b₀ : Y₀ ⟶ A₀'} {a₀' : A₀ ⟶ Y₀'} {b₀' : Y₀' ⟶ A₀'} {θ₀ : a₀ ≫ b₀ ⟶ a₀' ≫ b₀'} (h : HEqCell θ θ₀)
    {Q : A' ⟶ V} {Q₀ : A₀' ⟶ V} (hQ : HEq Q Q₀) :
    HEqCell (P ◁ ((α_ a b Q).inv ≫ (θ ▷ Q) ≫ (α_ a' b' Q).hom)) (P₀ ◁ ((α_ a₀ b₀ Q₀).inv ≫ (θ₀ ▷ Q₀) ≫ (α_ a₀' b₀' Q₀).hom)) :=
  HEqCell.whiskerLeft rfl hP ((HEqCell.strip_assoc _).trans ((HEqCell.whiskerRight rfl hQ h).trans (HEqCell.strip_assoc _).symm))

/-- The frame congruence as a bare `HEq`. -/
theorem heq_sandwich_congr {T A A₀ Y Y' A' V Y₀ Y₀' A₀' : B} {P : T ⟶ A} {P₀ : T ⟶ A₀} (hP : HEq P P₀)
    {a : A ⟶ Y} {b : Y ⟶ A'} {a' : A ⟶ Y'} {b' : Y' ⟶ A'} {θ : a ≫ b ⟶ a' ≫ b'}
    {a₀ : A₀ ⟶ Y₀} {b₀ : Y₀ ⟶ A₀'} {a₀' : A₀ ⟶ Y₀'} {b₀' : Y₀' ⟶ A₀'} {θ₀ : a₀ ≫ b₀ ⟶ a₀' ≫ b₀'} (h : HEqCell θ θ₀)
    {Q : A' ⟶ V} {Q₀ : A₀' ⟶ V} (hQ : HEq Q Q₀) :
    HEq (P ◁ ((α_ a b Q).inv ≫ (θ ▷ Q) ≫ (α_ a' b' Q).hom)) (P₀ ◁ ((α_ a₀ b₀ Q₀).inv ≫ (θ₀ ▷ Q₀) ≫ (α_ a₀' b₀' Q₀).hom)) :=
  (HEqCell.sandwich_congr hP h hQ).hθ

/-- **A landed brick whose boundaries are not composites**, whiskered without `α_` (`unitBlockMerge f g`, whose target is the one
1-cell `f ⊗ₘ g`): against the two-factor cell `θ'` it is `HEqCell`-equal to, in the kit's frame. -/
theorem heq_sandwich_of_cell {T A A' V A₀ A₀' Y Y' : B} (P : T ⟶ A) {u v : A ⟶ A'} (θ : u ⟶ v) (Q : A' ⟶ V)
    {a : A₀ ⟶ Y} {b : Y ⟶ A₀'} {a' : A₀ ⟶ Y'} {b' : Y' ⟶ A₀'} {θ' : a ≫ b ⟶ a' ≫ b'} (h : HEqCell θ θ')
    {P₀ : T ⟶ A₀} (hP : HEq P P₀) {Q₀ : A₀' ⟶ V} (hQ : HEq Q Q₀) :
    HEq (P ◁ (θ ▷ Q)) (P₀ ◁ ((α_ a b Q₀).inv ≫ (θ' ▷ Q₀) ≫ (α_ a' b' Q₀).hom)) :=
  (HEqCell.whiskerLeft rfl hP ((HEqCell.whiskerRight rfl hQ h).trans (HEqCell.strip_assoc _).symm)).hθ

/-- The same when the brick is a 1-cell whiskering a two-factor cell (`braidNat f g` is `braid X Y ◁ Σ_{g,f}` up to casts): the whiskering
1-cell joins the prefix. -/
theorem heq_sandwich_of_whiskerLeft_cell {T A A' V A₀ M A₀' Y Y' : B} (P : T ⟶ A) {u v : A ⟶ A'} (θ : u ⟶ v) (Q : A' ⟶ V)
    {w : A₀ ⟶ M} {a : M ⟶ Y} {b : Y ⟶ A₀'} {a' : M ⟶ Y'} {b' : Y' ⟶ A₀'} {θ' : a ≫ b ⟶ a' ≫ b'} (h : HEqCell θ (w ◁ θ'))
    {P₀ : T ⟶ A₀} (hP : HEq P P₀) {Q₀ : A₀' ⟶ V} (hQ : HEq Q Q₀) :
    HEq (P ◁ (θ ▷ Q)) ((P₀ ≫ w) ◁ ((α_ a b Q₀).inv ≫ (θ' ▷ Q₀) ≫ (α_ a' b' Q₀).hom)) :=
  ((HEqCell.whiskerLeft rfl hP ((HEqCell.whiskerRight rfl hQ h).trans (HEqCell.whisker_assoc w θ' Q₀))).trans
    ((HEqCell.comp_whiskerLeft P₀ w (θ' ▷ Q₀)).symm.trans
      (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.strip_assoc (θ' ▷ Q₀)).symm))).hθ

/-- The reassociation between two consecutive frames of an unbundled brick (the explicit middle cast of row (ii): the first piece's prefix `P` and the second's `P ≫ a`). -/
theorem unbundle_mid_eq {T A M V : B} (P : T ⟶ A) (a : A ⟶ M) (R : M ⟶ V) : P ≫ (a ≫ R) = (P ≫ a) ≫ R :=
  (Bicategory.Strict.assoc P a R).symm

/-- The frame of a right-whiskered brick is the frame of the brick with the whiskering 1-cell joined to the suffix. -/
theorem HEqCell.frame_whiskerRight {T A Y Y' A' W V : B} (P : T ⟶ A) {a : A ⟶ Y} {b : Y ⟶ A'} {a' : A ⟶ Y'} {b' : Y' ⟶ A'}
    (θ : a ≫ b ⟶ a' ≫ b') (w : A' ⟶ W) (Q : W ⟶ V) :
    HEqCell (P ◁ ((θ ▷ w) ▷ Q)) (P ◁ ((α_ a b (w ≫ Q)).inv ≫ (θ ▷ (w ≫ Q)) ≫ (α_ a' b' (w ≫ Q)).hom)) :=
  HEqCell.whiskerLeft rfl HEq.rfl ((HEqCell.whiskerRight_comp θ w Q).symm.trans (HEqCell.strip_assoc _).symm)

/-- The frame of a left-whiskered brick is the frame of the brick with the whiskering 1-cell joined to the prefix. -/
theorem HEqCell.frame_whiskerLeft {T A M Y Y' A' V : B} (P : T ⟶ A) (w : A ⟶ M) {a : M ⟶ Y} {b : Y ⟶ A'} {a' : M ⟶ Y'} {b' : Y' ⟶ A'}
    (θ : a ≫ b ⟶ a' ≫ b') (Q : A' ⟶ V) :
    HEqCell (P ◁ ((w ◁ θ) ▷ Q)) ((P ≫ w) ◁ ((α_ a b Q).inv ≫ (θ ▷ Q) ≫ (α_ a' b' Q).hom)) :=
  (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.whisker_assoc w θ Q)).trans
    ((HEqCell.comp_whiskerLeft P w (θ ▷ Q)).symm.trans (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.strip_assoc _).symm))

/-- The frame of a vertical composite of two bricks `θ₁ ≫ θ₂` is the vertical composite of the frames of `θ₁` and `θ₂`
(the frame's `α_`s stripped; `comp_whiskerRight`, `whiskerLeft_comp`). -/
theorem HEqCell.frame_comp {T A Y Y' Y'' A' V : B} (P : T ⟶ A) {a : A ⟶ Y} {b : Y ⟶ A'} {a' : A ⟶ Y'} {b' : Y' ⟶ A'}
    {a'' : A ⟶ Y''} {b'' : Y'' ⟶ A'} (θ₁ : a ≫ b ⟶ a' ≫ b') (θ₂ : a' ≫ b' ⟶ a'' ≫ b'') (Q : A' ⟶ V) :
    HEqCell (P ◁ ((α_ a b Q).inv ≫ ((θ₁ ≫ θ₂) ▷ Q) ≫ (α_ a'' b'' Q).hom)) ((P ◁ (θ₁ ▷ Q)) ≫ (P ◁ (θ₂ ▷ Q))) :=
  (HEqCell.whiskerLeft rfl HEq.rfl (HEqCell.strip_assoc _)).trans
    (HEqCell.of_eq (by rw [comp_whiskerRight, whiskerLeft_comp]))

/-! ### Row (ii): unbundling a fused brick inside its frame -/

/-- **Row (ii), fused FIRST argument, `.hom`** (`u` is passed first): the frame of `Σ_{u ≫ v, k}` is the frame of `Σ_{u,k}` (suffix
extended by `wrapHom Wl (v ⊗ₘ 𝟙 Y')`), the reassociation cast, the frame of `Σ_{v,k}` (prefix extended by `wrapHom Wl (u ⊗ₘ 𝟙 Y)`). -/
theorem unbundle_fst_hom (obj : Strand m → B) (Wl : List (Strand m)) {T V X X' X'' Y Y' : B}
    (P : T ⟶ wrapObj obj Wl (X ⊗ Y)) (u : X ⟶ X') (v : X' ⟶ X'') (k : Y ⟶ Y') (Q : wrapObj obj Wl (X'' ⊗ Y') ⟶ V) :
    HEq (P ◁ ((α_ (wrapHom obj Wl (𝟙 X ⊗ₘ k)) (wrapHom obj Wl ((u ≫ v) ⊗ₘ 𝟙 Y')) Q).inv ≫
          ((wrapIso obj Wl (blockInterchange (u ≫ v) k)).hom ▷ Q) ≫
          (α_ (wrapHom obj Wl ((u ≫ v) ⊗ₘ 𝟙 Y)) (wrapHom obj Wl (𝟙 X'' ⊗ₘ k)) Q).hom))
      ((P ◁ ((α_ (wrapHom obj Wl (𝟙 X ⊗ₘ k)) (wrapHom obj Wl (u ⊗ₘ 𝟙 Y')) (wrapHom obj Wl (v ⊗ₘ 𝟙 Y') ≫ Q)).inv ≫
          ((wrapIso obj Wl (blockInterchange u k)).hom ▷ (wrapHom obj Wl (v ⊗ₘ 𝟙 Y') ≫ Q)) ≫
          (α_ (wrapHom obj Wl (u ⊗ₘ 𝟙 Y)) (wrapHom obj Wl (𝟙 X' ⊗ₘ k)) (wrapHom obj Wl (v ⊗ₘ 𝟙 Y') ≫ Q)).hom)) ≫
        (eqToHom (unbundle_mid_eq P (wrapHom obj Wl (u ⊗ₘ 𝟙 Y)) (wrapHom obj Wl (𝟙 X' ⊗ₘ k) ≫ (wrapHom obj Wl (v ⊗ₘ 𝟙 Y') ≫ Q))) ≫
        ((P ≫ wrapHom obj Wl (u ⊗ₘ 𝟙 Y)) ◁ ((α_ (wrapHom obj Wl (𝟙 X' ⊗ₘ k)) (wrapHom obj Wl (v ⊗ₘ 𝟙 Y')) Q).inv ≫
          ((wrapIso obj Wl (blockInterchange v k)).hom ▷ Q) ≫
          (α_ (wrapHom obj Wl (v ⊗ₘ 𝟙 Y)) (wrapHom obj Wl (𝟙 X'' ⊗ₘ k)) Q).hom)))) := by
  have h₁ : HEqCell (wrapIso obj Wl (blockInterchange (u ≫ v) k)).hom
      (wrapIso obj Wl (whiskerRightIso (blockInterchange u k) (v ⊗ₘ 𝟙 Y') ≪≫
        (α_ (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ k) (v ⊗ₘ 𝟙 Y') ≪≫ whiskerLeftIso (u ⊗ₘ 𝟙 Y) (blockInterchange v k)))).hom :=
    wrapIso_cell_congr obj Wl (blockInterchange_comp_fst_split_cell u v k)
  rw [wrapIso_trans, wrapIso_trans, Iso.trans_hom, Iso.trans_hom] at h₁
  have hκ : IsCast (P ◁ ((wrapIso obj Wl (α_ (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ k) (v ⊗ₘ 𝟙 Y'))).hom ▷ Q)) :=
    IsCast.whiskerLeft P (IsCast.whiskerRight (wrapIso_isCast obj Wl (IsCastIso.associator _ _ _)) Q)
  have p₁ := (HEqCell.whiskerLeft (f := P) (f' := P) rfl HEq.rfl (HEqCell.whiskerRight (g := Q) (g' := Q) rfl HEq.rfl
    (wrapIso_whiskerRight_cell obj Wl (blockInterchange u k) (v ⊗ₘ 𝟙 Y')))).trans (HEqCell.frame_whiskerRight P _ _ Q)
  have p₂ := (HEqCell.whiskerLeft (f := P) (f' := P) rfl HEq.rfl (HEqCell.whiskerRight (g := Q) (g' := Q) rfl HEq.rfl
    (wrapIso_whiskerLeft_cell obj Wl (u ⊗ₘ 𝟙 Y) (blockInterchange v k)))).trans (HEqCell.frame_whiskerLeft P _ _ Q)
  exact ((HEqCell.sandwich_congr HEq.rfl h₁ HEq.rfl).trans ((HEqCell.frame_comp P _ _ Q).trans
    (HEqCell.comp p₁ ((HEqCell.of_eq (by rw [comp_whiskerRight, whiskerLeft_comp])).trans
      ((HEqCell.strip_cast_left hκ _).trans (p₂.trans (HEqCell.strip_cast_left (IsCast.eqToHom _) _).symm)))))).hθ

/-- **Row (ii), fused FIRST argument, `.inv`** (`v` is passed first): the frame of `Σ_{v,k}` (prefix extended by `wrapHom Wl (u ⊗ₘ 𝟙 Y)`),
the reassociation cast, the frame of `Σ_{u,k}` (suffix extended by `wrapHom Wl (v ⊗ₘ 𝟙 Y')`). -/
theorem unbundle_fst_inv (obj : Strand m → B) (Wl : List (Strand m)) {T V X X' X'' Y Y' : B}
    (P : T ⟶ wrapObj obj Wl (X ⊗ Y)) (u : X ⟶ X') (v : X' ⟶ X'') (k : Y ⟶ Y') (Q : wrapObj obj Wl (X'' ⊗ Y') ⟶ V) :
    HEq (P ◁ ((α_ (wrapHom obj Wl ((u ≫ v) ⊗ₘ 𝟙 Y)) (wrapHom obj Wl (𝟙 X'' ⊗ₘ k)) Q).inv ≫
          ((wrapIso obj Wl (blockInterchange (u ≫ v) k)).inv ▷ Q) ≫
          (α_ (wrapHom obj Wl (𝟙 X ⊗ₘ k)) (wrapHom obj Wl ((u ≫ v) ⊗ₘ 𝟙 Y')) Q).hom))
      (((P ≫ wrapHom obj Wl (u ⊗ₘ 𝟙 Y)) ◁ ((α_ (wrapHom obj Wl (v ⊗ₘ 𝟙 Y)) (wrapHom obj Wl (𝟙 X'' ⊗ₘ k)) Q).inv ≫
          ((wrapIso obj Wl (blockInterchange v k)).inv ▷ Q) ≫
          (α_ (wrapHom obj Wl (𝟙 X' ⊗ₘ k)) (wrapHom obj Wl (v ⊗ₘ 𝟙 Y')) Q).hom)) ≫
        (eqToHom (unbundle_mid_eq P (wrapHom obj Wl (u ⊗ₘ 𝟙 Y)) (wrapHom obj Wl (𝟙 X' ⊗ₘ k) ≫ (wrapHom obj Wl (v ⊗ₘ 𝟙 Y') ≫ Q))).symm ≫
        (P ◁ ((α_ (wrapHom obj Wl (u ⊗ₘ 𝟙 Y)) (wrapHom obj Wl (𝟙 X' ⊗ₘ k)) (wrapHom obj Wl (v ⊗ₘ 𝟙 Y') ≫ Q)).inv ≫
          ((wrapIso obj Wl (blockInterchange u k)).inv ▷ (wrapHom obj Wl (v ⊗ₘ 𝟙 Y') ≫ Q)) ≫
          (α_ (wrapHom obj Wl (𝟙 X ⊗ₘ k)) (wrapHom obj Wl (u ⊗ₘ 𝟙 Y')) (wrapHom obj Wl (v ⊗ₘ 𝟙 Y') ≫ Q)).hom)))) := by
  have h₁ : HEqCell (wrapIso obj Wl (blockInterchange (u ≫ v) k)).inv
      (wrapIso obj Wl (whiskerRightIso (blockInterchange u k) (v ⊗ₘ 𝟙 Y') ≪≫
        (α_ (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ k) (v ⊗ₘ 𝟙 Y') ≪≫ whiskerLeftIso (u ⊗ₘ 𝟙 Y) (blockInterchange v k)))).inv :=
    wrapIso_cell_congr_inv obj Wl (blockInterchange_comp_fst_split_cell_inv u v k)
  rw [wrapIso_trans, wrapIso_trans, Iso.trans_inv, Iso.trans_inv] at h₁
  have hκ : IsCast (P ◁ ((wrapIso obj Wl (α_ (u ⊗ₘ 𝟙 Y) (𝟙 X' ⊗ₘ k) (v ⊗ₘ 𝟙 Y'))).inv ▷ Q)) :=
    IsCast.whiskerLeft P (IsCast.whiskerRight (wrapIso_isCast obj Wl (IsCastIso.associator _ _ _)).inv Q)
  have p₁ := (HEqCell.whiskerLeft (f := P) (f' := P) rfl HEq.rfl (HEqCell.whiskerRight (g := Q) (g' := Q) rfl HEq.rfl
    (wrapIso_whiskerLeft_cell_inv obj Wl (u ⊗ₘ 𝟙 Y) (blockInterchange v k)))).trans (HEqCell.frame_whiskerLeft P _ _ Q)
  have p₂ := (HEqCell.whiskerLeft (f := P) (f' := P) rfl HEq.rfl (HEqCell.whiskerRight (g := Q) (g' := Q) rfl HEq.rfl
    (wrapIso_whiskerRight_cell_inv obj Wl (blockInterchange u k) (v ⊗ₘ 𝟙 Y')))).trans (HEqCell.frame_whiskerRight P _ _ Q)
  exact ((HEqCell.sandwich_congr HEq.rfl h₁ HEq.rfl).trans ((HEqCell.frame_comp P _ _ Q).trans
    (HEqCell.comp ((HEqCell.of_eq (by rw [comp_whiskerRight, whiskerLeft_comp])).trans ((HEqCell.strip_cast_right _ hκ).trans p₁))
      (p₂.trans (HEqCell.strip_cast_left (IsCast.eqToHom _) _).symm)))).hθ

/-- **Row (ii), fused SECOND argument, `.hom`** (`g₂` is passed first): the frame of `Σ_{f,g₂}` (prefix extended by
`wrapHom Wl (𝟙 X ⊗ₘ g₁)`), the reassociation cast, the frame of `Σ_{f,g₁}` (suffix extended by `wrapHom Wl (𝟙 X' ⊗ₘ g₂)`). -/
theorem unbundle_snd_hom (obj : Strand m → B) (Wl : List (Strand m)) {T V X X' Y Y' Y'' : B}
    (P : T ⟶ wrapObj obj Wl (X ⊗ Y)) (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'') (Q : wrapObj obj Wl (X' ⊗ Y'') ⟶ V) :
    HEq (P ◁ ((α_ (wrapHom obj Wl (𝟙 X ⊗ₘ (g₁ ≫ g₂))) (wrapHom obj Wl (f ⊗ₘ 𝟙 Y'')) Q).inv ≫
          ((wrapIso obj Wl (blockInterchange f (g₁ ≫ g₂))).hom ▷ Q) ≫
          (α_ (wrapHom obj Wl (f ⊗ₘ 𝟙 Y)) (wrapHom obj Wl (𝟙 X' ⊗ₘ (g₁ ≫ g₂))) Q).hom))
      (((P ≫ wrapHom obj Wl (𝟙 X ⊗ₘ g₁)) ◁ ((α_ (wrapHom obj Wl (𝟙 X ⊗ₘ g₂)) (wrapHom obj Wl (f ⊗ₘ 𝟙 Y'')) Q).inv ≫
          ((wrapIso obj Wl (blockInterchange f g₂)).hom ▷ Q) ≫
          (α_ (wrapHom obj Wl (f ⊗ₘ 𝟙 Y')) (wrapHom obj Wl (𝟙 X' ⊗ₘ g₂)) Q).hom)) ≫
        (eqToHom (unbundle_mid_eq P (wrapHom obj Wl (𝟙 X ⊗ₘ g₁)) (wrapHom obj Wl (f ⊗ₘ 𝟙 Y') ≫ (wrapHom obj Wl (𝟙 X' ⊗ₘ g₂) ≫ Q))).symm ≫
        (P ◁ ((α_ (wrapHom obj Wl (𝟙 X ⊗ₘ g₁)) (wrapHom obj Wl (f ⊗ₘ 𝟙 Y')) (wrapHom obj Wl (𝟙 X' ⊗ₘ g₂) ≫ Q)).inv ≫
          ((wrapIso obj Wl (blockInterchange f g₁)).hom ▷ (wrapHom obj Wl (𝟙 X' ⊗ₘ g₂) ≫ Q)) ≫
          (α_ (wrapHom obj Wl (f ⊗ₘ 𝟙 Y)) (wrapHom obj Wl (𝟙 X' ⊗ₘ g₁)) (wrapHom obj Wl (𝟙 X' ⊗ₘ g₂) ≫ Q)).hom)))) := by
  have h₁ : HEqCell (wrapIso obj Wl (blockInterchange f (g₁ ≫ g₂))).hom
      (wrapIso obj Wl (whiskerLeftIso (𝟙 X ⊗ₘ g₁) (blockInterchange f g₂) ≪≫
        ((α_ (𝟙 X ⊗ₘ g₁) (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ g₂)).symm ≪≫ whiskerRightIso (blockInterchange f g₁) (𝟙 X' ⊗ₘ g₂)))).hom :=
    wrapIso_cell_congr obj Wl (blockInterchange_comp_snd_split_cell f g₁ g₂)
  rw [wrapIso_trans, wrapIso_trans, Iso.trans_hom, Iso.trans_hom] at h₁
  have hκ : IsCast (P ◁ ((wrapIso obj Wl (α_ (𝟙 X ⊗ₘ g₁) (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ g₂)).symm).hom ▷ Q)) :=
    IsCast.whiskerLeft P (IsCast.whiskerRight (wrapIso_isCast obj Wl (IsCastIso.associator _ _ _).symm) Q)
  have p₁ := (HEqCell.whiskerLeft (f := P) (f' := P) rfl HEq.rfl (HEqCell.whiskerRight (g := Q) (g' := Q) rfl HEq.rfl
    (wrapIso_whiskerLeft_cell obj Wl (𝟙 X ⊗ₘ g₁) (blockInterchange f g₂)))).trans (HEqCell.frame_whiskerLeft P _ _ Q)
  have p₂ := (HEqCell.whiskerLeft (f := P) (f' := P) rfl HEq.rfl (HEqCell.whiskerRight (g := Q) (g' := Q) rfl HEq.rfl
    (wrapIso_whiskerRight_cell obj Wl (blockInterchange f g₁) (𝟙 X' ⊗ₘ g₂)))).trans (HEqCell.frame_whiskerRight P _ _ Q)
  exact ((HEqCell.sandwich_congr HEq.rfl h₁ HEq.rfl).trans ((HEqCell.frame_comp P _ _ Q).trans
    (HEqCell.comp p₁ ((HEqCell.of_eq (by rw [comp_whiskerRight, whiskerLeft_comp])).trans
      ((HEqCell.strip_cast_left hκ _).trans (p₂.trans (HEqCell.strip_cast_left (IsCast.eqToHom _) _).symm)))))).hθ

/-- **Row (ii), fused SECOND argument, `.inv`** (`g₁` is passed first): the frame of `Σ_{f,g₁}` (suffix extended by
`wrapHom Wl (𝟙 X' ⊗ₘ g₂)`), the reassociation cast, the frame of `Σ_{f,g₂}` (prefix extended by `wrapHom Wl (𝟙 X ⊗ₘ g₁)`). -/
theorem unbundle_snd_inv (obj : Strand m → B) (Wl : List (Strand m)) {T V X X' Y Y' Y'' : B}
    (P : T ⟶ wrapObj obj Wl (X ⊗ Y)) (f : X ⟶ X') (g₁ : Y ⟶ Y') (g₂ : Y' ⟶ Y'') (Q : wrapObj obj Wl (X' ⊗ Y'') ⟶ V) :
    HEq (P ◁ ((α_ (wrapHom obj Wl (f ⊗ₘ 𝟙 Y)) (wrapHom obj Wl (𝟙 X' ⊗ₘ (g₁ ≫ g₂))) Q).inv ≫
          ((wrapIso obj Wl (blockInterchange f (g₁ ≫ g₂))).inv ▷ Q) ≫
          (α_ (wrapHom obj Wl (𝟙 X ⊗ₘ (g₁ ≫ g₂))) (wrapHom obj Wl (f ⊗ₘ 𝟙 Y'')) Q).hom))
      ((P ◁ ((α_ (wrapHom obj Wl (f ⊗ₘ 𝟙 Y)) (wrapHom obj Wl (𝟙 X' ⊗ₘ g₁)) (wrapHom obj Wl (𝟙 X' ⊗ₘ g₂) ≫ Q)).inv ≫
          ((wrapIso obj Wl (blockInterchange f g₁)).inv ▷ (wrapHom obj Wl (𝟙 X' ⊗ₘ g₂) ≫ Q)) ≫
          (α_ (wrapHom obj Wl (𝟙 X ⊗ₘ g₁)) (wrapHom obj Wl (f ⊗ₘ 𝟙 Y')) (wrapHom obj Wl (𝟙 X' ⊗ₘ g₂) ≫ Q)).hom)) ≫
        (eqToHom (unbundle_mid_eq P (wrapHom obj Wl (𝟙 X ⊗ₘ g₁)) (wrapHom obj Wl (f ⊗ₘ 𝟙 Y') ≫ (wrapHom obj Wl (𝟙 X' ⊗ₘ g₂) ≫ Q))) ≫
        ((P ≫ wrapHom obj Wl (𝟙 X ⊗ₘ g₁)) ◁ ((α_ (wrapHom obj Wl (f ⊗ₘ 𝟙 Y')) (wrapHom obj Wl (𝟙 X' ⊗ₘ g₂)) Q).inv ≫
          ((wrapIso obj Wl (blockInterchange f g₂)).inv ▷ Q) ≫
          (α_ (wrapHom obj Wl (𝟙 X ⊗ₘ g₂)) (wrapHom obj Wl (f ⊗ₘ 𝟙 Y'')) Q).hom)))) := by
  have h₁ : HEqCell (wrapIso obj Wl (blockInterchange f (g₁ ≫ g₂))).inv
      (wrapIso obj Wl (whiskerLeftIso (𝟙 X ⊗ₘ g₁) (blockInterchange f g₂) ≪≫
        ((α_ (𝟙 X ⊗ₘ g₁) (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ g₂)).symm ≪≫ whiskerRightIso (blockInterchange f g₁) (𝟙 X' ⊗ₘ g₂)))).inv :=
    wrapIso_cell_congr_inv obj Wl (blockInterchange_comp_snd_split_cell_inv f g₁ g₂)
  rw [wrapIso_trans, wrapIso_trans, Iso.trans_inv, Iso.trans_inv] at h₁
  have hκ : IsCast (P ◁ ((wrapIso obj Wl (α_ (𝟙 X ⊗ₘ g₁) (f ⊗ₘ 𝟙 Y') (𝟙 X' ⊗ₘ g₂)).symm).inv ▷ Q)) :=
    IsCast.whiskerLeft P (IsCast.whiskerRight (wrapIso_isCast obj Wl (IsCastIso.associator _ _ _).symm).inv Q)
  have p₁ := (HEqCell.whiskerLeft (f := P) (f' := P) rfl HEq.rfl (HEqCell.whiskerRight (g := Q) (g' := Q) rfl HEq.rfl
    (wrapIso_whiskerRight_cell_inv obj Wl (blockInterchange f g₁) (𝟙 X' ⊗ₘ g₂)))).trans (HEqCell.frame_whiskerRight P _ _ Q)
  have p₂ := (HEqCell.whiskerLeft (f := P) (f' := P) rfl HEq.rfl (HEqCell.whiskerRight (g := Q) (g' := Q) rfl HEq.rfl
    (wrapIso_whiskerLeft_cell_inv obj Wl (𝟙 X ⊗ₘ g₁) (blockInterchange f g₂)))).trans (HEqCell.frame_whiskerLeft P _ _ Q)
  exact ((HEqCell.sandwich_congr HEq.rfl h₁ HEq.rfl).trans ((HEqCell.frame_comp P _ _ Q).trans
    (HEqCell.comp ((HEqCell.of_eq (by rw [comp_whiskerRight, whiskerLeft_comp])).trans ((HEqCell.strip_cast_right _ hκ).trans p₁))
      (p₂.trans (HEqCell.strip_cast_left (IsCast.eqToHom _) _).symm)))).hθ

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
