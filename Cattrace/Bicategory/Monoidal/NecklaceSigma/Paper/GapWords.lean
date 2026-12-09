import Cattrace.Bicategory.Monoidal.NecklaceSigma.Paper.NestDissolve

/-!
# The core-instance encoding kit, layer W (module 4l): the dissolution's braid 1-cells as braid words (W4l)

`gapBraidIn`/`gapBraidOut` are written on the cores' objects; Σ-std wants braid WORDS on the arrangements (`IsBraidWord`). `gapWordIn`/
`gapWordOut` are the same braids as `IsBraidWord.blockBraid` letters composed, `gapBraidIn_heq`/`gapBraidOut_heq` identify the two under
`HEq` (`braid` on equal objects is the library's `tbc_heq_braid`, SlotUnitForms/TransportBraidCell), and `wrapHomR_gapForm_heq` folds the wrappers that joined the gap into the gap form (`gapForm_cons`). Node
`lem_necklace_sigma_kit_windows`.
-/

universe w v u

namespace Cattrace.MonoidalBicategory.NecklaceSigma.Paper

open CategoryTheory Bicategory Cattrace.Combinatorics Cattrace.NecklaceSigma Cattrace.MonoidalBicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod
open Cattrace.BraidedMonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {m : ℕ}

attribute [local instance] MonoidalBicategory.strict MonoidalBicategory.isGrayMonoid

/-! ### Lists and objects -/

/-- The strands `Wl` in the order they arrive above the rest `R`: `wrapListR (w :: Wl) R = wrapListR Wl (w :: R)` (= `Wl.reverse ++ R`). -/
def wrapListR : List (Strand m) → List (Strand m) → List (Strand m)
  | [], R => R
  | w :: Wl, R => wrapListR Wl (w :: R)

theorem wrapListR_eq : ∀ (Wl R : List (Strand m)), wrapListR Wl R = Wl.reverse ++ R
  | [], _ => rfl
  | w :: Wl, R => by rw [wrapListR, wrapListR_eq Wl, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- `wrapObjR` on an arrangement's object is the arrangement with the strands in front. -/
theorem wrapObjR_tensorStrands (obj : Strand m → B) : ∀ (Wl R : List (Strand m)),
    wrapObjR obj Wl (tensorStrands obj R) = tensorStrands obj (wrapListR Wl R)
  | [], _ => rfl
  | w :: Wl, R => wrapObjR_tensorStrands obj Wl (w :: R)

/-- `wrapObj` on an arrangement's object. -/
theorem wrapObj_tensorStrands (obj : Strand m → B) : ∀ (Wl L : List (Strand m)),
    wrapObj obj Wl (tensorStrands obj L) = tensorStrands obj (Wl ++ L)
  | [], _ => rfl
  | w :: Wl, L => by rw [wrapObj, wrapObj_tensorStrands obj Wl L]; rfl

/-! ### The block braid letter of the dissolution and the words -/

theorem blockBraid_src_eq (obj : Strand m → B) (σ₁ σ₂ ρ : List (Strand m)) :
    tensorStrands obj ([] ++ (σ₁ ++ (σ₂ ++ ρ))) =
      tensorStrands obj [] ⊗ ((tensorStrands obj σ₁ ⊗ tensorStrands obj σ₂) ⊗ tensorStrands obj ρ) := by
  rw [tensorStrands_append, tensorStrands_append, tensorStrands_append, tensorObj_assoc]

theorem blockBraid_tgt_eq (obj : Strand m → B) (σ₁ σ₂ ρ : List (Strand m)) :
    tensorStrands obj [] ⊗ ((tensorStrands obj σ₂ ⊗ tensorStrands obj σ₁) ⊗ tensorStrands obj ρ) =
      tensorStrands obj ([] ++ (σ₂ ++ (σ₁ ++ ρ))) := by
  rw [tensorStrands_append, tensorStrands_append, tensorStrands_append, tensorObj_assoc]

/-- The block braid letter: the block `σ₁` past the block `σ₂`, the rest `ρ` above, nothing below (the carrier's `blockBraid` cell). -/
def blockBraidCell (obj : Strand m → B) (σ₁ σ₂ ρ : List (Strand m)) :
    tensorStrands obj ([] ++ (σ₁ ++ (σ₂ ++ ρ))) ⟶ tensorStrands obj ([] ++ (σ₂ ++ (σ₁ ++ ρ))) :=
  eqToHom (blockBraid_src_eq obj σ₁ σ₂ ρ) ≫
    (𝟙 (tensorStrands obj []) ⊗ₘ (braid (tensorStrands obj σ₁) (tensorStrands obj σ₂) ⊗ₘ 𝟙 (tensorStrands obj ρ))) ≫
    eqToHom (blockBraid_tgt_eq obj σ₁ σ₂ ρ)

theorem blockBraidCell_isBraidWord (obj : Strand m → B) (σ₁ σ₂ ρ : List (Strand m)) : IsBraidWord obj (blockBraidCell obj σ₁ σ₂ ρ) :=
  IsBraidWord.blockBraid obj [] σ₁ σ₂ ρ _ _

/-- The dissolution's left braid word: the strands `Wl` below the block `L` climb past it one by one, from the lowest. -/
def gapWordIn (obj : Strand m → B) : (Wl L R : List (Strand m)) →
    (tensorStrands obj (Wl ++ L ++ R) ⟶ tensorStrands obj (L ++ wrapListR Wl R))
  | [], _, _ => 𝟙 _
  | w :: Wl, L, R => blockBraidCell obj [w] (Wl ++ L) R ≫ gapWordIn obj Wl L (w :: R)

/-- The dissolution's right braid word: the strands come back below the block `L'`. -/
def gapWordOut (obj : Strand m → B) : (Wl L' R : List (Strand m)) →
    (tensorStrands obj (L' ++ wrapListR Wl R) ⟶ tensorStrands obj (Wl ++ L' ++ R))
  | [], _, _ => 𝟙 _
  | w :: Wl, L', R => gapWordOut obj Wl L' (w :: R) ≫ blockBraidCell obj (Wl ++ L') [w] R

theorem gapWordIn_isBraidWord (obj : Strand m → B) : ∀ (Wl L R : List (Strand m)), IsBraidWord obj (gapWordIn obj Wl L R)
  | [], _, _ => IsBraidWord.id obj _
  | w :: Wl, L, R => IsBraidWord.comp (blockBraidCell_isBraidWord obj [w] (Wl ++ L) R) (gapWordIn_isBraidWord obj Wl L (w :: R))

theorem gapWordOut_isBraidWord (obj : Strand m → B) : ∀ (Wl L' R : List (Strand m)), IsBraidWord obj (gapWordOut obj Wl L' R)
  | [], _, _ => IsBraidWord.id obj _
  | w :: Wl, L', R => IsBraidWord.comp (gapWordOut_isBraidWord obj Wl L' (w :: R)) (blockBraidCell_isBraidWord obj (Wl ++ L') [w] R)

/-! ### The braid 1-cells of the dissolution are the words -/

/-- One block braid letter against the dissolution's braid on the cores' objects. -/
theorem blockBraidCell_heq (obj : Strand m → B) (w : Strand m) (L R : List (Strand m)) {X Y : B} (hX : X = tensorStrands obj L)
    (hY : Y = tensorStrands obj R) :
    HEq (braid (obj w) X ⊗ₘ 𝟙 Y) (blockBraidCell obj [w] L R) := by
  subst hX hY
  have hw : obj w = tensorStrands obj [w] := paperObj_eq_tensorStrands obj [w]
  have s₁ : HEq (braid (obj w) (tensorStrands obj L) ⊗ₘ 𝟙 (tensorStrands obj R))
      (braid (tensorStrands obj [w]) (tensorStrands obj L) ⊗ₘ 𝟙 (tensorStrands obj R)) :=
    Cattrace.BraidedMonoidalBicategory.tbc_heq_tensorHom (congrArg (· ⊗ tensorStrands obj L) hw)
      (congrArg (tensorStrands obj L ⊗ ·) hw) rfl rfl (Cattrace.BraidedMonoidalBicategory.tbc_heq_braid hw rfl) HEq.rfl
  have s₂ : HEq (braid (tensorStrands obj [w]) (tensorStrands obj L) ⊗ₘ 𝟙 (tensorStrands obj R))
      (𝟙 (tensorStrands obj []) ⊗ₘ (braid (tensorStrands obj [w]) (tensorStrands obj L) ⊗ₘ 𝟙 (tensorStrands obj R))) :=
    heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _)
  have s₃ : HEq (𝟙 (tensorStrands obj []) ⊗ₘ (braid (tensorStrands obj [w]) (tensorStrands obj L) ⊗ₘ 𝟙 (tensorStrands obj R)))
      (blockBraidCell obj [w] L R) :=
    heq_of_eq_conj_hom (blockBraid_src_eq obj [w] L R) (blockBraid_tgt_eq obj [w] L R) rfl
  exact s₁.trans (s₂.trans s₃)

/-- A cast 1-cell in front of a heterogeneously equal 1-cell (the `eqToHom (assoc)` of `gapBraidIn`). -/
theorem heq_eqToHom_comp_hom' {X X' Y X₀ Y₀ : B} (hX : X = X₀) (hY : Y = Y₀) (h : X = X') {u : X' ⟶ Y} {u' : X₀ ⟶ Y₀} (hu : HEq u u') :
    HEq (eqToHom h ≫ u) u' := by
  subst hX hY h; cases eq_of_heq hu; rw [eqToHom_refl, Bicategory.Strict.id_comp]

theorem heq_comp_eqToHom_hom' {X Y Y' X₀ Y₀ : B} (hX : X = X₀) (hY : Y = Y₀) (h : Y' = Y) {u : X ⟶ Y'} {u' : X₀ ⟶ Y₀} (hu : HEq u u') :
    HEq (u ≫ eqToHom h) u' := by
  subst hX hY h; cases eq_of_heq hu; rw [eqToHom_refl, Bicategory.Strict.comp_id]

/-- The mirror block braid letter: the block `L` past the strand `w`. -/
theorem blockBraidCell_heq' (obj : Strand m → B) (w : Strand m) (L R : List (Strand m)) {X Y : B} (hX : X = tensorStrands obj L)
    (hY : Y = tensorStrands obj R) :
    HEq (braid X (obj w) ⊗ₘ 𝟙 Y) (blockBraidCell obj L [w] R) := by
  subst hX hY
  have hw : obj w = tensorStrands obj [w] := paperObj_eq_tensorStrands obj [w]
  have s₁ : HEq (braid (tensorStrands obj L) (obj w) ⊗ₘ 𝟙 (tensorStrands obj R))
      (braid (tensorStrands obj L) (tensorStrands obj [w]) ⊗ₘ 𝟙 (tensorStrands obj R)) :=
    Cattrace.BraidedMonoidalBicategory.tbc_heq_tensorHom (congrArg (tensorStrands obj L ⊗ ·) hw)
      (congrArg (· ⊗ tensorStrands obj L) hw) rfl rfl (Cattrace.BraidedMonoidalBicategory.tbc_heq_braid rfl hw) HEq.rfl
  have s₂ : HEq (braid (tensorStrands obj L) (tensorStrands obj [w]) ⊗ₘ 𝟙 (tensorStrands obj R))
      (𝟙 (tensorStrands obj []) ⊗ₘ (braid (tensorStrands obj L) (tensorStrands obj [w]) ⊗ₘ 𝟙 (tensorStrands obj R))) :=
    heq_of_eq_conj_hom (unit_tensorObj _) (unit_tensorObj _).symm (id_tensorHom_unit _)
  have s₃ : HEq (𝟙 (tensorStrands obj []) ⊗ₘ (braid (tensorStrands obj L) (tensorStrands obj [w]) ⊗ₘ 𝟙 (tensorStrands obj R)))
      (blockBraidCell obj L [w] R) :=
    heq_of_eq_conj_hom (blockBraid_src_eq obj L [w] R) (blockBraid_tgt_eq obj L [w] R) rfl
  exact s₁.trans (s₂.trans s₃)

/-! ### The objects of the braid 1-cells against the arrangements -/

theorem gapIn_src_eq (obj : Strand m → B) (Wl L R : List (Strand m)) :
    wrapObj obj Wl (tensorStrands obj L) ⊗ tensorStrands obj R = tensorStrands obj (Wl ++ L ++ R) := by
  rw [wrapObj_tensorStrands, ← tensorStrands_append]

theorem gapIn_tgt_eq (obj : Strand m → B) (Wl L R : List (Strand m)) :
    tensorStrands obj L ⊗ wrapObjR obj Wl (tensorStrands obj R) = tensorStrands obj (L ++ wrapListR Wl R) := by
  rw [wrapObjR_tensorStrands, ← tensorStrands_append]

/-- The middle object of one step: after the strand `w` has crossed the block. -/
theorem gapIn_mid_eq (obj : Strand m → B) (w : Strand m) (Wl L R : List (Strand m)) :
    (wrapObj obj Wl (tensorStrands obj L) ⊗ obj w) ⊗ tensorStrands obj R = tensorStrands obj (Wl ++ L ++ (w :: R)) := by
  rw [wrapObj_tensorStrands, tensorObj_assoc]
  exact (tensorStrands_append obj (Wl ++ L) (w :: R)).symm

/-- The middle object of one step on the way back: before the strand `w` crosses the block again. -/
theorem gapOut_mid_eq (obj : Strand m → B) (w : Strand m) (Wl L R : List (Strand m)) :
    wrapObj obj Wl (tensorStrands obj L) ⊗ (obj w ⊗ tensorStrands obj R) = tensorStrands obj (Wl ++ L ++ (w :: R)) := by
  rw [wrapObj_tensorStrands]
  exact (tensorStrands_append obj (Wl ++ L) (w :: R)).symm

/-- **The left braid 1-cell is the left word.** -/
theorem gapBraidIn_heq (obj : Strand m → B) : ∀ (Wl L R : List (Strand m)),
    HEq (gapBraidIn obj Wl (tensorStrands obj L) (tensorStrands obj R)) (gapWordIn obj Wl L R)
  | [], L, R => congr_arg_heq (fun Z : B => (𝟙 Z : Z ⟶ Z)) (gapIn_src_eq obj [] L R)
  | w :: Wl, L, R => by
    show HEq ((braid (obj w) (wrapObj obj Wl (tensorStrands obj L)) ⊗ₘ 𝟙 (tensorStrands obj R)) ≫
      (eqToHom (tensorObj_assoc _ _ _) ≫ gapBraidIn obj Wl (tensorStrands obj L) (obj w ⊗ tensorStrands obj R)))
      (blockBraidCell obj [w] (Wl ++ L) R ≫ gapWordIn obj Wl L (w :: R))
    exact heq_comp_congr (gapIn_src_eq obj (w :: Wl) L R) (gapIn_mid_eq obj w Wl L R) (gapIn_tgt_eq obj (w :: Wl) L R)
      (blockBraidCell_heq obj w (Wl ++ L) R (wrapObj_tensorStrands obj Wl L) rfl)
      (heq_eqToHom_comp_hom' (gapIn_mid_eq obj w Wl L R) (gapIn_tgt_eq obj Wl L (w :: R)) _ (gapBraidIn_heq obj Wl L (w :: R)))

/-- **The right braid 1-cell is the right word.** -/
theorem gapBraidOut_heq (obj : Strand m → B) : ∀ (Wl L' R : List (Strand m)),
    HEq (gapBraidOut obj Wl (tensorStrands obj L') (tensorStrands obj R)) (gapWordOut obj Wl L' R)
  | [], L', R => congr_arg_heq (fun Z : B => (𝟙 Z : Z ⟶ Z)) (gapIn_src_eq obj [] L' R)
  | w :: Wl, L', R => by
    show HEq (gapBraidOut obj Wl (tensorStrands obj L') (obj w ⊗ tensorStrands obj R) ≫
      (eqToHom (tensorObj_assoc _ _ _).symm ≫ (braid (wrapObj obj Wl (tensorStrands obj L')) (obj w) ⊗ₘ 𝟙 (tensorStrands obj R))))
      (gapWordOut obj Wl L' (w :: R) ≫ blockBraidCell obj (Wl ++ L') [w] R)
    exact heq_comp_congr (gapIn_tgt_eq obj (w :: Wl) L' R) (gapOut_mid_eq obj w Wl L' R) (gapIn_src_eq obj (w :: Wl) L' R)
      (gapBraidOut_heq obj Wl L' (w :: R))
      (heq_eqToHom_comp_hom' (gapOut_mid_eq obj w Wl L' R) (gapIn_src_eq obj (w :: Wl) L' R) _
        (blockBraidCell_heq' obj w (Wl ++ L') R (wrapObj_tensorStrands obj Wl L') rfl))

/-! ### The wrappers that joined the gap, folded into the gap form -/

/-- `wrapHomR` is functorial. -/
theorem wrapHomR_comp (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {Y Y' Y'' : B} (k : Y ⟶ Y') (k' : Y' ⟶ Y''),
    wrapHomR obj Wl (k ≫ k') = wrapHomR obj Wl k ≫ wrapHomR obj Wl k'
  | [], _, _, _, _, _ => rfl
  | w :: Wl, _, _, _, k, k' => by
    show wrapHomR obj Wl (𝟙 (obj w) ⊗ₘ (k ≫ k')) =
      wrapHomR obj Wl (𝟙 (obj w) ⊗ₘ k) ≫ wrapHomR obj Wl (𝟙 (obj w) ⊗ₘ k')
    rw [id_tensorHom_comp]
    exact wrapHomR_comp obj Wl _ _

/-- `wrapHomR` of a cast is a cast. -/
theorem wrapHomR_eqToHom (obj : Strand m → B) : ∀ (Wl : List (Strand m)) {Y Y' : B} (h : Y = Y'),
    wrapHomR obj Wl (eqToHom h) = eqToHom (congrArg (wrapObjR obj Wl) h)
  | [], _, _, _ => rfl
  | w :: Wl, _, _, h => by
    show wrapHomR obj Wl (𝟙 (obj w) ⊗ₘ eqToHom h) = _
    rw [id_tensorHom_eqToHom]
    exact wrapHomR_eqToHom obj Wl _

/-- The wrappers that joined the gap fold into the gap form (`gapForm_cons`, strand by strand). -/
theorem wrapHomR_gapForm_heq (obj : Strand m → B) : ∀ (Wl G : List (Strand m)) {ins outs : List (Strand m)}
    (c : paperObj obj ins ⟶ paperObj obj outs) (ρ₀ : List (Strand m)),
    HEq (wrapHomR obj Wl (gapForm obj G c ρ₀)) (gapForm obj (wrapListR Wl G) c ρ₀)
  | [], _, _, _, _, _ => HEq.rfl
  | w :: Wl, G, _, _, c, ρ₀ => by
    show HEq (wrapHomR obj Wl (𝟙 (obj w) ⊗ₘ gapForm obj G c ρ₀)) (gapForm obj (wrapListR Wl (w :: G)) c ρ₀)
    rw [gapForm_cons]
    exact wrapHomR_gapForm_heq obj Wl (w :: G) c ρ₀

end Cattrace.MonoidalBicategory.NecklaceSigma.Paper
