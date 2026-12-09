import Cattrace.Bicategory.Monoidal.SlotUnitForms.Hex

/-!
# The crossing hexagons of the generated words (`SlotUnitForms.CrossHex`)

The letter hexagons of G4's side-B walks: two events on different strands pass a generated crossing word in either
order, and the "block" of a walk in which the letters `C` (a bottom source), `N`, `P` pass the two engine swaps.

* Generic (any bicategory): `front_cell_comm` (a generated cell commutes with a cell two or more positions deeper),
  `hex_swap_reading` (a letter hexagon re-read with the carried letter as the letter, into the hypothesis of
  `swap_rest_of`), `conj_conj_cancel`, `hex_prod` (the hexagon of a pair of letters in `B × B`),
  `unitSwapIso_symm_eq_conj`; monoidal: `postNat_prod_conj_right`.
* Braided: the generated crossings in their generated association, `blockCrossL`/`crossNatL` (three letters) and
  `pairCross`/`pairCrossNat` (the strand over a pair, five letters), with their two-event hexagons
  `crossNatL_squarePaste_comm`, `pairCross_letter1_squarePaste_comm`, `pairCrossNat_squarePaste_comm`; the hexagons
  of the `N`-letter (`nLetter_pairCross_hex`, `nLetter_blockCross_hex`) and of the `P`-letter (`pLetterSwapMid`,
  `pLetterSwap_before_eq`, `pLetterSwap_after_eq`, `pLetter_pairCross_hex`, `pLetter_blockCross_hex`) against the
  swaps `G1 ⊙ G2b ≅ G2b ⊙ G1`, `G1 ⊙ G2a ≅ G2a ⊙ G1`; the twelve-cell block `walkBlock_twoSwaps`,
  `walkBlock_twoSwaps_whiskered` (the body of `g1eBSq1Blk202`).
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Cattrace.MonoidalBicategory CategoryTheory.Prod CategoryTheory.Pseudofunctor.StrongTrans

namespace Cattrace

section Shapes

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A cell `c` on the two front factors of a word commutes with any 2-cell `θ` on the tail (whisker exchange and the
naturality of the associator): the shape of G4's "disjoint factors" squares. -/
theorem front_cell_comm {P Q R S U : B} {a : P ⟶ Q} {b : Q ⟶ R} {a' : P ⟶ S} {b' : S ⟶ R} (c : a ≫ b ≅ a' ≫ b')
    {t t' : R ⟶ U} (θ : t ⟶ t') :
    (α_ a b t).inv ≫ c.hom ▷ t ≫ (α_ a' b' t).hom ≫ a' ◁ (b' ◁ θ) =
      a ◁ (b ◁ θ) ≫ (α_ a b t').inv ≫ c.hom ▷ t' ≫ (α_ a' b' t').hom := by
  rw [← associator_naturality_right, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]

/-- **A letter hexagon re-read with the carried letter as the letter.** Six cells on three directions `F` (two letters
`F₁ ⊙ F₂` swapped by `G` into `F₁' ⊙ F₂'`), `S` (the carried letter, passing them by `C₁`, `C₂`, `C₁'`, `C₂'`) and `DD`
(the swap after `S`). Read with `F₂`/`A₂` as the letter, the hexagon is `C₁⁻¹ ▷ A₂ ; ⟦G, C₂⁻¹⟧ = ⟦C₁'⁻¹, DD⟧ ; F₁' ◁ C₂'⁻¹`
(the form `Word.transport_swap` and the crossing hexagons produce); read with `S` as the letter it is
`G ▷ S'' ; ⟦C₁', C₂'⟧ = ⟦C₁, C₂⟧ ; S ◁ DD`, the hypothesis of `swap_rest_of`. -/
theorem hex_swap_reading {X R' R'' R₁ P Q Q' Q₁ : B} {F₁ : X ⟶ R'} {F₂ : R' ⟶ R''} {F₁' : X ⟶ R₁} {F₂' : R₁ ⟶ R''}
    {S'' : R'' ⟶ Q} {S' : R' ⟶ Q'} {S₁ : R₁ ⟶ Q₁} {S : X ⟶ P} {A₁ : P ⟶ Q'} {A₂ : Q' ⟶ Q} {A₁' : P ⟶ Q₁} {A₂' : Q₁ ⟶ Q}
    {G : F₁ ≫ F₂ ≅ F₁' ≫ F₂'} {C₂' : F₂' ≫ S'' ≅ S₁ ≫ A₂'} {C₁' : F₁' ≫ S₁ ≅ S ≫ A₁'} {C₂ : F₂ ≫ S'' ≅ S' ≫ A₂}
    {C₁ : F₁ ≫ S' ≅ S ≫ A₁} {DD : A₁ ≫ A₂ ≅ A₁' ≫ A₂'}
    (h : C₁.inv ▷ A₂ ≫ (squarePaste G C₂.symm).hom = (squarePaste C₁'.symm DD).hom ≫ F₁' ◁ C₂'.inv) :
    G.hom ▷ S'' ≫ (squarePaste C₁' C₂').hom = (squarePaste C₁ C₂).hom ≫ S ◁ DD.hom := by
  simp only [squarePaste_hom, Iso.symm_hom, Category.assoc] at h ⊢
  rw [← cancel_epi (C₁.inv ▷ A₂ ≫ (α_ _ _ _).hom ≫ F₁ ◁ C₂.inv ≫ (α_ _ _ _).inv)]
  simp only [Category.assoc]
  rw [reassoc_of% h]
  simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, whiskerLeft_inv_hom_assoc, inv_hom_whiskerRight_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- A square conjugated by `κ` and back by `M = κ⁻¹` on its letters is the square. -/
theorem conj_conj_cancel {X Z : B} {a : X ⟶ X} {u u' : X ⟶ Z} {b : Z ⟶ Z}
    (κ : u ≅ u') (M : u' ≅ u) (hM : M = κ.symm) (ξ : a ≫ u ≅ u ≫ b) :
    whiskerLeftIso a κ ≪≫ (whiskerLeftIso a M ≪≫ ξ ≪≫ whiskerRightIso M.symm b) ≪≫
        whiskerRightIso κ.symm b = ξ := by
  subst hM
  ext
  simp

end Shapes

section Prod

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- **The letter hexagon of a pair of letters in `B × B`** is the pair of the two hexagons (`squarePaste_prod`; the
whiskerings and compositions of `B × B` are componentwise). -/
theorem hex_prod {X₁ X₁f X₁g X₁fg X₂ X₂f X₂g X₂fg : B}
    {w : X₁ ⟶ X₂} {wf : X₁f ⟶ X₂f} {wg : X₁g ⟶ X₂g} {wfg : X₁fg ⟶ X₂fg}
    {a₁ : X₁ ⟶ X₁f} {a₁' : X₁g ⟶ X₁fg} {b₁ : X₁ ⟶ X₁g} {b₁' : X₁f ⟶ X₁fg}
    {a₂ : X₂ ⟶ X₂f} {a₂' : X₂g ⟶ X₂fg} {b₂ : X₂ ⟶ X₂g} {b₂' : X₂f ⟶ X₂fg}
    {σ : a₁ ≫ wf ≅ w ≫ a₂} {σ' : a₁' ≫ wfg ≅ wg ≫ a₂'} {τ : b₁ ≫ wg ≅ w ≫ b₂} {τ' : b₁' ≫ wfg ≅ wf ≫ b₂'}
    {I₁ : a₁ ≫ b₁' ≅ b₁ ≫ a₁'} {I₂ : a₂ ≫ b₂' ≅ b₂ ≫ a₂'}
    {Y₁ Y₁f Y₁g Y₁fg Y₂ Y₂f Y₂g Y₂fg : B}
    {v : Y₁ ⟶ Y₂} {vf : Y₁f ⟶ Y₂f} {vg : Y₁g ⟶ Y₂g} {vfg : Y₁fg ⟶ Y₂fg}
    {c₁ : Y₁ ⟶ Y₁f} {c₁' : Y₁g ⟶ Y₁fg} {d₁ : Y₁ ⟶ Y₁g} {d₁' : Y₁f ⟶ Y₁fg}
    {c₂ : Y₂ ⟶ Y₂f} {c₂' : Y₂g ⟶ Y₂fg} {d₂ : Y₂ ⟶ Y₂g} {d₂' : Y₂f ⟶ Y₂fg}
    {ρ : c₁ ≫ vf ≅ v ≫ c₂} {ρ' : c₁' ≫ vfg ≅ vg ≫ c₂'} {π : d₁ ≫ vg ≅ v ≫ d₂} {π' : d₁' ≫ vfg ≅ vf ≫ d₂'}
    {J₁ : c₁ ≫ d₁' ≅ d₁ ≫ c₁'} {J₂ : c₂ ≫ d₂' ≅ d₂ ≫ c₂'}
    (h : whiskerRightIso I₁.symm wfg ≪≫ squarePaste σ τ' = squarePaste τ σ' ≪≫ whiskerLeftIso w I₂.symm)
    (h' : whiskerRightIso J₁.symm vfg ≪≫ squarePaste ρ π' = squarePaste π ρ' ≪≫ whiskerLeftIso v J₂.symm) :
    whiskerRightIso (Iso.prod I₁ J₁ : (a₁ ×ₘ c₁) ≫ (b₁' ×ₘ d₁') ≅ (b₁ ×ₘ d₁) ≫ (a₁' ×ₘ c₁')).symm (wfg ×ₘ vfg) ≪≫
        @squarePaste (B × B) _ (X₁, Y₁) (X₁f, Y₁f) (X₁fg, Y₁fg) (X₂, Y₂) (X₂f, Y₂f) (X₂fg, Y₂fg) (a₁ ×ₘ c₁) (b₁' ×ₘ d₁')
          (a₂ ×ₘ c₂) (b₂' ×ₘ d₂') (w ×ₘ v) (wf ×ₘ vf) (wfg ×ₘ vfg) (Iso.prod σ ρ) (Iso.prod τ' π') =
      @squarePaste (B × B) _ (X₁, Y₁) (X₁g, Y₁g) (X₁fg, Y₁fg) (X₂, Y₂) (X₂g, Y₂g) (X₂fg, Y₂fg) (b₁ ×ₘ d₁) (a₁' ×ₘ c₁')
          (b₂ ×ₘ d₂) (a₂' ×ₘ c₂') (w ×ₘ v) (wg ×ₘ vg) (wfg ×ₘ vfg) (Iso.prod τ π) (Iso.prod σ' ρ') ≪≫
        whiskerLeftIso (w ×ₘ v) (Iso.prod I₂ J₂ : (a₂ ×ₘ c₂) ≫ (b₂' ×ₘ d₂') ≅ (b₂ ×ₘ d₂) ≫ (a₂' ×ₘ c₂')).symm := by
  rw [← squarePaste_prod, ← squarePaste_prod]
  exact Iso.ext (Prod.ext (congrArg Iso.hom h) (congrArg Iso.hom h'))

end Prod

section Conj

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The inverse of a unit swap, as a conjugate of `r ; l⁻¹` by the removals. -/
theorem unitSwapIso_symm_eq_conj {X X' : B} {e : X ⟶ X} {e' : X' ⟶ X'} (ι : e ≅ 𝟙 X) (ι' : e' ≅ 𝟙 X')
    (g : X ⟶ X') :
    (unitSwapIso ι ι' g).symm = whiskerLeftIso g ι' ≪≫ (ρ_ g ≪≫ (λ_ g).symm) ≪≫ whiskerRightIso ι.symm g := by
  ext
  simp [unitSwapIso_inv]

variable [MonoidalBicategory B]

/-- `⊗` on a pair of squares whose second square is conjugated on its letters: the conjugations come out as
`U ⊗ κ` (`postNat_conj_letters`, `prod_conj_letters`, `conj_refl_letters`). -/
theorem postNat_prod_conj_right {X₁ X₁' Y₁ Y₁' : B} {a₁ : X₁ ⟶ X₁'} {w₁ : X₁' ⟶ Y₁'} {v₁ : X₁ ⟶ Y₁} {b₁ : Y₁ ⟶ Y₁'}
    (ξ₁ : a₁ ≫ w₁ ≅ v₁ ≫ b₁) {X₂ X₂' Y₂ Y₂' : B} {a₂ : X₂ ⟶ X₂'} {w₂ w₀₂ : X₂' ⟶ Y₂'} {v₂ v₀₂ : X₂ ⟶ Y₂}
    {b₂ : Y₂ ⟶ Y₂'} (κ₂' : w₀₂ ≅ w₂) (κ₂ : v₀₂ ≅ v₂) (ξ₂ : a₂ ≫ w₂ ≅ v₂ ≫ b₂) :
    postNat (tensorFun B) (Iso.prod ξ₁ (whiskerLeftIso a₂ κ₂' ≪≫ ξ₂ ≪≫ whiskerRightIso κ₂.symm b₂) :
        (a₁ ×ₘ a₂) ≫ (w₁ ×ₘ w₀₂) ≅ (v₁ ×ₘ v₀₂) ≫ (b₁ ×ₘ b₂)) =
      whiskerLeftIso (a₁ ⊗ₘ a₂) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl w₁) κ₂')) ≪≫
        postNat (tensorFun B) (Iso.prod ξ₁ ξ₂ : (a₁ ×ₘ a₂) ≫ (w₁ ×ₘ w₂) ≅ (v₁ ×ₘ v₂) ≫ (b₁ ×ₘ b₂)) ≪≫
        whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl v₁) κ₂)).symm (b₁ ⊗ₘ b₂) := by
  rw [postNat_conj_letters, prod_conj_letters, conj_refl_letters]

end Conj

namespace BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B]

section Cross

variable {Z Zf Zg Zfg W Wf Wg Wfg T Tf Tg Tfg : B} {z₁ : Z ⟶ Zf} {z₂ : Zf ⟶ Zfg} {z₂' : Z ⟶ Zg} {z₁' : Zg ⟶ Zfg}
  {w₁ : W ⟶ Wf} {w₂ : Wf ⟶ Wfg} {w₂' : W ⟶ Wg} {w₁' : Wg ⟶ Wfg} {t₁ : T ⟶ Tf} {t₂ : Tf ⟶ Tfg} {t₂' : T ⟶ Tg}
  {t₁' : Tg ⟶ Tfg}

/-- The block crossing `⟦Z ▷ W⟧` on the rest `T` in the generated association `(a• ⊙ (b ⊗ U)) ⊙ a`. -/
abbrev blockCrossL (Z W T : B) : Z ⊗ (W ⊗ T) ⟶ W ⊗ (Z ⊗ T) :=
  (assocInv Z W T ≫ (braid Z W ⊗ₘ 𝟙 T)) ≫ assoc W Z T

/-- The pseudonaturality square of the block crossing in the generated association (`Word.transport` of the generated
crossing words at a 1-cell on one strand, units on the others). -/
def crossNatL {Z Z' W W' T T' : B} (z : Z ⟶ Z') (w : W ⟶ W') (t : T ⟶ T') :
    (z ⊗ₘ (w ⊗ₘ t)) ≫ blockCrossL Z' W' T' ≅ blockCrossL Z W T ≫ (w ⊗ₘ (z ⊗ₘ t)) :=
  compNat (compNat (assocInvNat z w t) (whiskerNatRight (braidNat z w) t)) (assocNat w z t)

/-- **Two events cross `⟦Z ▷ W⟧` in either order**, in the generated association (`crossNat_squarePaste_comm`). -/
theorem crossNatL_squarePaste_comm (θz : z₁ ≫ z₂ ≅ z₂' ≫ z₁') (θw : w₁ ≫ w₂ ≅ w₂' ≫ w₁')
    (θt : t₁ ≫ t₂ ≅ t₂' ≫ t₁') :
    whiskerRightIso (nestedInterchangeR θz θw θt).symm (blockCrossL Zfg Wfg Tfg) ≪≫
        squarePaste (crossNatL z₁ w₁ t₁) (crossNatL z₂ w₂ t₂) =
      squarePaste (crossNatL z₂' w₂' t₂') (crossNatL z₁' w₁' t₁') ≪≫
        whiskerLeftIso (blockCrossL Z W T) (nestedInterchangeR θw θz θt).symm :=
  squarePaste_hcomp_conj (compNat (assocInvNat z₁ w₁ t₁) (whiskerNatRight (braidNat z₁ w₁) t₁))
    (compNat (assocInvNat z₁' w₁' t₁') (whiskerNatRight (braidNat z₁' w₁') t₁'))
    (compNat (assocInvNat z₂' w₂' t₂') (whiskerNatRight (braidNat z₂' w₂') t₂'))
    (compNat (assocInvNat z₂ w₂ t₂) (whiskerNatRight (braidNat z₂ w₂) t₂))
    (assocNat w₁ z₁ t₁) (assocNat w₁' z₁' t₁') (assocNat w₂' z₂' t₂') (assocNat w₂ z₂ t₂) _ _ _
    (squarePaste_hcomp_conj (assocInvNat z₁ w₁ t₁) (assocInvNat z₁' w₁' t₁') (assocInvNat z₂' w₂' t₂')
      (assocInvNat z₂ w₂ t₂) (whiskerNatRight (braidNat z₁ w₁) t₁) (whiskerNatRight (braidNat z₁' w₁') t₁')
      (whiskerNatRight (braidNat z₂' w₂') t₂') (whiskerNatRight (braidNat z₂ w₂) t₂) _ _ _
      (crossLetter_assocInv θz θw θt) (crossLetter_braid θz θw θt))
    (crossLetter_assoc θz θw θt)

variable {U Uf Ug Ufg V Vf Vg Vfg : B} {u₁ : U ⟶ Uf} {u₂ : Uf ⟶ Ufg} {u₂' : U ⟶ Ug} {u₁' : Ug ⟶ Ufg}
  {v₁ : V ⟶ Vf} {v₂ : Vf ⟶ Vfg} {v₂' : V ⟶ Vg} {v₁' : Vg ⟶ Vfg}


/-- The whiskered first letter `U_Z ⊗ a•_{U,V,T}` of the pair crossing under two events: the unit letter on `Z`
(`idNat_squarePaste_comm`) paired with `crossLetter_assocInv` and carried through `⊗` (`postNat_squarePaste_comm`). -/
theorem pairCross_letter1_squarePaste_comm (θz : z₁ ≫ z₂ ≅ z₂' ≫ z₁') (θu : u₁ ≫ u₂ ≅ u₂' ≫ u₁')
    (θv : v₁ ≫ v₂ ≅ v₂' ≫ v₁') (θt : t₁ ≫ t₂ ≅ t₂' ≫ t₁') :
    whiskerRightIso (nestedInterchangeR θz θu (postNat (tensorFun B)
          (Iso.prod θv θt : (v₁ ×ₘ t₁) ≫ (v₂ ×ₘ t₂) ≅ (v₂' ×ₘ t₂') ≫ (v₁' ×ₘ t₁')))).symm
          (𝟙 Zfg ⊗ₘ assocInv Ufg Vfg Tfg) ≪≫
        squarePaste (whiskerNatLeft z₁ (assocInvNat u₁ v₁ t₁)) (whiskerNatLeft z₂ (assocInvNat u₂ v₂ t₂)) =
      squarePaste (whiskerNatLeft z₂' (assocInvNat u₂' v₂' t₂')) (whiskerNatLeft z₁' (assocInvNat u₁' v₁' t₁')) ≪≫
        whiskerLeftIso (𝟙 Z ⊗ₘ assocInv U V T) (nestedInterchangeR θz (postNat (tensorFun B)
          (Iso.prod θu θv : (u₁ ×ₘ v₁) ≫ (u₂ ×ₘ v₂) ≅ (u₂' ×ₘ v₂') ≫ (u₁' ×ₘ v₁'))) θt).symm := by
  have h := postNat_squarePaste_comm (tensorFun B)
    (hex_prod (idNat_squarePaste_comm θz) (crossLetter_assocInv θu θv θt))
  rw [show whiskerNatLeft z₁ (assocInvNat u₁ v₁ t₁) =
      postNat (tensorFun B) ((idNat z₁).prod (assocInvNat u₁ v₁ t₁)) from rfl,
    show whiskerNatLeft z₂ (assocInvNat u₂ v₂ t₂) =
      postNat (tensorFun B) ((idNat z₂).prod (assocInvNat u₂ v₂ t₂)) from rfl,
    show whiskerNatLeft z₂' (assocInvNat u₂' v₂' t₂') =
      postNat (tensorFun B) ((idNat z₂').prod (assocInvNat u₂' v₂' t₂')) from rfl,
    show whiskerNatLeft z₁' (assocInvNat u₁' v₁' t₁') =
      postNat (tensorFun B) ((idNat z₁').prod (assocInvNat u₁' v₁' t₁')) from rfl]
  exact h

/-- The crossing of the strand `Z` over the pair `(U, V)` on the rest `T`, in the generated association and nesting:
`(((U_Z ⊗ a•) ⊙ a•) ⊙ (b ⊗ U_T)) ⊙ (a ⊙ a)`. -/
abbrev pairCross (Z U V T : B) : Z ⊗ (U ⊗ (V ⊗ T)) ⟶ U ⊗ (V ⊗ (Z ⊗ T)) :=
  (((𝟙 Z ⊗ₘ assocInv U V T) ≫ assocInv Z (U ⊗ V) T) ≫ (braid Z (U ⊗ V) ⊗ₘ 𝟙 T)) ≫
    (assoc (U ⊗ V) Z T ≫ assoc U V (Z ⊗ T))

/-- The pseudonaturality square of the pair crossing (`Word.transport` of the generated pair-crossing words). -/
def pairCrossNat {Z Z' U U' V V' T T' : B} (z : Z ⟶ Z') (u : U ⟶ U') (v : V ⟶ V') (t : T ⟶ T') :
    (z ⊗ₘ (u ⊗ₘ (v ⊗ₘ t))) ≫ pairCross Z' U' V' T' ≅ pairCross Z U V T ≫ (u ⊗ₘ (v ⊗ₘ (z ⊗ₘ t))) :=
  compNat (compNat (compNat (whiskerNatLeft z (assocInvNat u v t)) (assocInvNat z (u ⊗ₘ v) t))
      (whiskerNatRight (braidNat z (u ⊗ₘ v)) t))
    (compNat (assocNat (u ⊗ₘ v) z t) (assocNat u v (z ⊗ₘ t)))

/-- **Two events cross the pair crossing in either order**: the five letter commutations (`idNat_squarePaste_comm` and
`crossLetter_assocInv` paired under `⊗` for the whiskered letter, `crossLetter_assocInv`, `crossLetter_braid`,
`crossLetter_assoc` twice) pasted by `squarePaste_hcomp_conj` along the generated tree. The interchanges before and after
are the right-nested strand interchanges on `Z ⊗ (U ⊗ (V ⊗ T))` and `U ⊗ (V ⊗ (Z ⊗ T))`. -/
theorem pairCrossNat_squarePaste_comm (θz : z₁ ≫ z₂ ≅ z₂' ≫ z₁') (θu : u₁ ≫ u₂ ≅ u₂' ≫ u₁')
    (θv : v₁ ≫ v₂ ≅ v₂' ≫ v₁') (θt : t₁ ≫ t₂ ≅ t₂' ≫ t₁') :
    whiskerRightIso (nestedInterchangeR θz θu (postNat (tensorFun B)
          (Iso.prod θv θt : (v₁ ×ₘ t₁) ≫ (v₂ ×ₘ t₂) ≅ (v₂' ×ₘ t₂') ≫ (v₁' ×ₘ t₁')))).symm (pairCross Zfg Ufg Vfg Tfg) ≪≫
        squarePaste (pairCrossNat z₁ u₁ v₁ t₁) (pairCrossNat z₂ u₂ v₂ t₂) =
      squarePaste (pairCrossNat z₂' u₂' v₂' t₂') (pairCrossNat z₁' u₁' v₁' t₁') ≪≫
        whiskerLeftIso (pairCross Z U V T) (nestedInterchangeR θu θv (postNat (tensorFun B)
          (Iso.prod θz θt : (z₁ ×ₘ t₁) ≫ (z₂ ×ₘ t₂) ≅ (z₂' ×ₘ t₂') ≫ (z₁' ×ₘ t₁')))).symm :=
  squarePaste_hcomp_conj (compNat (compNat (whiskerNatLeft z₁ (assocInvNat u₁ v₁ t₁)) (assocInvNat z₁ (u₁ ⊗ₘ v₁) t₁)) (whiskerNatRight (braidNat z₁ (u₁ ⊗ₘ v₁)) t₁))
      (compNat (compNat (whiskerNatLeft z₁' (assocInvNat u₁' v₁' t₁')) (assocInvNat z₁' (u₁' ⊗ₘ v₁') t₁')) (whiskerNatRight (braidNat z₁' (u₁' ⊗ₘ v₁')) t₁'))
      (compNat (compNat (whiskerNatLeft z₂' (assocInvNat u₂' v₂' t₂')) (assocInvNat z₂' (u₂' ⊗ₘ v₂') t₂')) (whiskerNatRight (braidNat z₂' (u₂' ⊗ₘ v₂')) t₂'))
      (compNat (compNat (whiskerNatLeft z₂ (assocInvNat u₂ v₂ t₂)) (assocInvNat z₂ (u₂ ⊗ₘ v₂) t₂)) (whiskerNatRight (braidNat z₂ (u₂ ⊗ₘ v₂)) t₂))
      (compNat (assocNat (u₁ ⊗ₘ v₁) z₁ t₁) (assocNat u₁ v₁ (z₁ ⊗ₘ t₁)))
      (compNat (assocNat (u₁' ⊗ₘ v₁') z₁' t₁') (assocNat u₁' v₁' (z₁' ⊗ₘ t₁')))
      (compNat (assocNat (u₂' ⊗ₘ v₂') z₂' t₂') (assocNat u₂' v₂' (z₂' ⊗ₘ t₂')))
      (compNat (assocNat (u₂ ⊗ₘ v₂) z₂ t₂) (assocNat u₂ v₂ (z₂ ⊗ₘ t₂))) _ _ _
    (squarePaste_hcomp_conj (compNat (whiskerNatLeft z₁ (assocInvNat u₁ v₁ t₁)) (assocInvNat z₁ (u₁ ⊗ₘ v₁) t₁))
      (compNat (whiskerNatLeft z₁' (assocInvNat u₁' v₁' t₁')) (assocInvNat z₁' (u₁' ⊗ₘ v₁') t₁'))
      (compNat (whiskerNatLeft z₂' (assocInvNat u₂' v₂' t₂')) (assocInvNat z₂' (u₂' ⊗ₘ v₂') t₂'))
      (compNat (whiskerNatLeft z₂ (assocInvNat u₂ v₂ t₂)) (assocInvNat z₂ (u₂ ⊗ₘ v₂) t₂))
        (whiskerNatRight (braidNat z₁ (u₁ ⊗ₘ v₁)) t₁)
      (whiskerNatRight (braidNat z₁' (u₁' ⊗ₘ v₁')) t₁')
      (whiskerNatRight (braidNat z₂' (u₂' ⊗ₘ v₂')) t₂')
      (whiskerNatRight (braidNat z₂ (u₂ ⊗ₘ v₂)) t₂) _ _ _
      (squarePaste_hcomp_conj (whiskerNatLeft z₁ (assocInvNat u₁ v₁ t₁))
      (whiskerNatLeft z₁' (assocInvNat u₁' v₁' t₁'))
      (whiskerNatLeft z₂' (assocInvNat u₂' v₂' t₂'))
      (whiskerNatLeft z₂ (assocInvNat u₂ v₂ t₂))
          (assocInvNat z₁ (u₁ ⊗ₘ v₁) t₁)
      (assocInvNat z₁' (u₁' ⊗ₘ v₁') t₁')
      (assocInvNat z₂' (u₂' ⊗ₘ v₂') t₂')
      (assocInvNat z₂ (u₂ ⊗ₘ v₂) t₂) _ _ _
        (pairCross_letter1_squarePaste_comm θz θu θv θt)
        (crossLetter_assocInv θz (postNat (tensorFun B) (Iso.prod θu θv : (u₁ ×ₘ v₁) ≫ (u₂ ×ₘ v₂) ≅ (u₂' ×ₘ v₂') ≫ (u₁' ×ₘ v₁'))) θt))
      (crossLetter_braid θz (postNat (tensorFun B) (Iso.prod θu θv : (u₁ ×ₘ v₁) ≫ (u₂ ×ₘ v₂) ≅ (u₂' ×ₘ v₂') ≫ (u₁' ×ₘ v₁'))) θt))
    (squarePaste_hcomp_conj (assocNat (u₁ ⊗ₘ v₁) z₁ t₁)
      (assocNat (u₁' ⊗ₘ v₁') z₁' t₁')
      (assocNat (u₂' ⊗ₘ v₂') z₂' t₂')
      (assocNat (u₂ ⊗ₘ v₂) z₂ t₂)
        (assocNat u₁ v₁ (z₁ ⊗ₘ t₁))
      (assocNat u₁' v₁' (z₁' ⊗ₘ t₁'))
      (assocNat u₂' v₂' (z₂' ⊗ₘ t₂'))
      (assocNat u₂ v₂ (z₂ ⊗ₘ t₂)) _ _ _
      (crossLetter_assoc θz (postNat (tensorFun B) (Iso.prod θu θv : (u₁ ×ₘ v₁) ≫ (u₂ ×ₘ v₂) ≅ (u₂' ×ₘ v₂') ≫ (u₁' ×ₘ v₁'))) θt)
      (crossLetter_assoc θv θu (postNat (tensorFun B) (Iso.prod θz θt : (z₁ ×ₘ t₁) ≫ (z₂ ×ₘ t₂) ≅ (z₂' ×ₘ t₂') ≫ (z₁' ×ₘ t₁')))))

end Cross

section Layers

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] {A A' : B}

/-- **The `N`-letter and the swap of `G1` past the pair crossing** (the strand `A` over `(A', A)`): the event
`U ⊗ (U ⊗ (U ⊗ N))` on the rest strands passes the two crossings `G1e ⊙ G2b` and `G2b ⊙ G1e'` compatibly with the
engine swap `σ₁ = pairCrossNat U U U G1` (`pairCrossNat_squarePaste_comm` at the unit swaps and `N ⊙ G1 ≅ G1 ⊙ N`), read
with the `N`-letter as the letter (`hex_swap_reading`), in the form of `swap_rest_of`'s hypothesis. -/
theorem nLetter_pairCross_hex (N : A ⟶ A) :
    (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)).hom ▷
          (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))) ≫
        (squarePaste (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))).symm
          (tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm)))).hom =
      (squarePaste (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm)))
          (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))).symm).hom ≫
        (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))) ◁
          (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)).hom := by
  have e₁ : tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm)) = nestedInterchangeR (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (λ_ (𝟙 A') ≪≫ (ρ_ (𝟙 A')).symm) (postNat (tensorFun B) (Iso.prod (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (crossNatL (𝟙 A') (𝟙 A') N).symm :
      (𝟙 A ×ₘ blockCrossL A' A' A) ≫ (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))) ≅
        (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))) ≫ (𝟙 A ×ₘ blockCrossL A' A' A))) := by
    rw [tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat]; rfl
  have e₂ : tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm)) = nestedInterchangeR (λ_ (𝟙 A') ≪≫ (ρ_ (𝟙 A')).symm) (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (postNat (tensorFun B) (Iso.prod (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (crossNatL (𝟙 A') (𝟙 A') N).symm :
      (𝟙 A ×ₘ blockCrossL A' A' A) ≫ (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))) ≅
        (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))) ≫ (𝟙 A ×ₘ blockCrossL A' A' A))) := by
    rw [tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat]; rfl
  have h := pairCrossNat_squarePaste_comm (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (λ_ (𝟙 A') ≪≫ (ρ_ (𝟙 A')).symm) (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (crossNatL (𝟙 A') (𝟙 A') N).symm
  rw [← e₁, ← e₂] at h
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at h'
  exact hex_swap_reading (C₂ := (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))).symm)
    (C₁' := (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))).symm) h'

/-- **The `N`-letter and the swap of `G1` past the crossing `⟦A' ▷ A⟧`**: the same at `σ₂ = crossNatL U U (U ⊗ G1)`
(`crossNatL_squarePaste_comm`). -/
theorem nLetter_blockCross_hex (N : A ⟶ A) :
    (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)).hom ▷
          (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))) ≫
        (squarePaste (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))).symm
          (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm)))).hom =
      (squarePaste (tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm)))
          (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))).symm).hom ≫
        (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))) ◁
          (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)).hom := by
  have e₁ : tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm)) = nestedInterchangeR (λ_ (𝟙 A') ≪≫ (ρ_ (𝟙 A')).symm) (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (postNat (tensorFun B) (Iso.prod (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (crossNatL (𝟙 A') (𝟙 A') N).symm :
      (𝟙 A ×ₘ blockCrossL A' A' A) ≫ (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))) ≅
        (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))) ≫ (𝟙 A ×ₘ blockCrossL A' A' A))) := by
    rw [tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat]; rfl
  have e₂ : tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm)) = nestedInterchangeR (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (λ_ (𝟙 A') ≪≫ (ρ_ (𝟙 A')).symm) (postNat (tensorFun B) (Iso.prod (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (crossNatL (𝟙 A') (𝟙 A') N).symm :
      (𝟙 A ×ₘ blockCrossL A' A' A) ≫ (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))) ≅
        (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))) ≫ (𝟙 A ×ₘ blockCrossL A' A' A))) := by
    rw [tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat]; rfl
  have h := crossNatL_squarePaste_comm (λ_ (𝟙 A') ≪≫ (ρ_ (𝟙 A')).symm) (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (postNat (tensorFun B) (Iso.prod (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (crossNatL (𝟙 A') (𝟙 A') N).symm :
      (𝟙 A ×ₘ blockCrossL A' A' A) ≫ (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))) ≅
        (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))) ≫ (𝟙 A ×ₘ blockCrossL A' A' A)))
  rw [← e₁, ← e₂] at h
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom] at h'
  exact hex_swap_reading (C₂ := (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))).symm)
    (C₁' := (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))).symm) h'

end Layers



section PLayer

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] {A A' : B}

/-- **The `P`-letter's swap with `G1` after the pair crossing**, between `G1e' = U ⊗ (U ⊗ (U ⊗ G1))` and the letter
`U ⊗ (P ⊗ U)` on `A' ⊗ (A ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))`: the strand interchange of the refined letters conjugated by the
refinement `κ'` of the idle strands (the form the two `P`-hexagons share). -/
def pLetterSwapMid (P : A ⟶ A) : (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) ≫ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A' ⊗ A))))) ≅ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) :=
  whiskerLeftIso (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (nestedInterchangeR (λ_ (𝟙 A') ≪≫ (ρ_ (𝟙 A')).symm) (λ_ P ≪≫ (ρ_ P).symm) (postNat (tensorFun B) (Iso.prod (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (unitSwapIso (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)).symm (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)).symm (blockCrossL A' A' A)).symm :
        (𝟙 A ×ₘ blockCrossL A' A' A) ≫ (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))) ≅ (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))) ≫ (𝟙 A ×ₘ blockCrossL A' A' A)))) ≪≫ whiskerRightIso (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A)))

/-- The refined strand interchange of `G1e` and the `P`-letter before the pair crossing, conjugated by the refinement
`κ`, is the generated swap `tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P G1))`. -/
theorem pLetterSwap_before_eq (P : A ⟶ A) :
    whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (nestedInterchangeR (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (λ_ (𝟙 A') ≪≫ (ρ_ (𝟙 A')).symm) (postNat (tensorFun B) (Iso.prod (λ_ P ≪≫ (ρ_ P).symm) (unitSwapIso (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)).symm (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)).symm (blockCrossL A' A' A)).symm :
        (𝟙 A ×ₘ blockCrossL A' A' A) ≫ (P ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))) ≅ (P ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))) ≫ (𝟙 A ×ₘ blockCrossL A' A' A)))) ≪≫ whiskerRightIso (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) = (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P (blockCrossL A' A' A)))) := by
  rw [tlComp₂₂_eq_postNat, tlComp₂₂_eq_postNat, blockInterchange_eq_postNat]
  simp only [nestedInterchangeR]
  rw [unitSwapIso_symm_eq_conj, postNat_prod_conj_right, postNat_prod_conj_right, postNat_prod_conj_right]
  exact conj_conj_cancel _ _ (Iso.ext rfl) _

/-- The refined strand interchange of `G1e` and the `P`-letter after the crossing `⟦A' ▷ A⟧`, conjugated by the
refinement `κ₁`, is the generated swap `blockInterchange P (U ⊗ (U ⊗ G1))`. -/
theorem pLetterSwap_after_eq (P : A ⟶ A) :
    whiskerLeftIso (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (nestedInterchangeR (λ_ P ≪≫ (ρ_ P).symm) (λ_ (𝟙 A') ≪≫ (ρ_ (𝟙 A')).symm) (postNat (tensorFun B) (Iso.prod (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (unitSwapIso (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)).symm (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)).symm (blockCrossL A' A' A)).symm :
        (𝟙 A ×ₘ blockCrossL A' A' A) ≫ (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))) ≅ (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))) ≫ (𝟙 A ×ₘ blockCrossL A' A' A)))) ≪≫ whiskerRightIso ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) = (blockInterchange P (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) := by
  rw [blockInterchange_eq_postNat]
  simp only [nestedInterchangeR]
  rw [(tlComp₂₂_eq_postNat A (unitSwapIso (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)).symm (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)).symm (blockCrossL A' A' A)).symm).symm, tlComp₂₂_symm, tlComp₂₂_unitSwapIso, ← tlComp₂₂_eq_postNat A',
    tlComp₂₂_symm, tlComp₂₂_unitSwapIso, unitSwapIso_symm_eq_conj, postNat_prod_conj_right]
  exact conj_conj_cancel _ _ (Iso.ext rfl) _

/-- **The `P`-letter and the swap of `G1` past the pair crossing**, with the generated cells: the carried letter
`U ⊗ (U ⊗ (P ⊗ U))` passes `G1e ⊙ G2b` and `G2b ⊙ G1e'` compatibly with `σ₁` (`pairCrossNat_squarePaste_comm` at the
`P`-event with refined idle strands, `hex_conj_events'` to the generated letters, `pLetterSwap_before_eq`), read with the
`P`-letter as the letter (`hex_swap_reading`). -/
theorem pLetter_pairCross_hex (P : A ⟶ A) :
    (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)).hom ▷ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (squarePaste (whiskerLeftIso (pairCross A A' A (A' ⊗ (A' ⊗ A))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (pairCrossNat (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (pairCross A A' A (A' ⊗ (A' ⊗ A)))) (pLetterSwapMid P)).hom =
      (squarePaste (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P (blockCrossL A' A' A)))) (whiskerLeftIso (pairCross A A' A (A' ⊗ (A' ⊗ A))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (pairCrossNat (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (pairCross A A' A (A' ⊗ (A' ⊗ A))))).hom ≫ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A))))) ◁ (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)).hom := by
  have h := pairCrossNat_squarePaste_comm (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (λ_ (𝟙 A') ≪≫ (ρ_ (𝟙 A')).symm) (λ_ P ≪≫ (ρ_ P).symm) (unitSwapIso (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)).symm (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)).symm (blockCrossL A' A' A)).symm
  have h₂ := hex_conj_events' (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) h
  rw [pLetterSwap_before_eq] at h₂
  have h' := congrArg Iso.hom h₂
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, squarePaste_hom, Category.assoc] at h'
  have h'' : (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P (blockCrossL A' A' A)))).inv ▷ (pairCross A A' A (A' ⊗ (A' ⊗ A))) ≫ (squarePaste (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)) (whiskerLeftIso (pairCross A A' A (A' ⊗ (A' ⊗ A))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (pairCrossNat (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (pairCross A A' A (A' ⊗ (A' ⊗ A)))).symm).hom =
      (squarePaste (whiskerLeftIso (pairCross A A' A (A' ⊗ (A' ⊗ A))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (pairCrossNat (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (pairCross A A' A (A' ⊗ (A' ⊗ A)))).symm (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A))).hom ≫ (pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ (pLetterSwapMid P).inv := by
    simp only [pLetterSwapMid, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv,
      squarePaste_hom, Category.assoc] at h' ⊢
    exact h'
  exact hex_swap_reading h''

/-- **The `P`-letter and the swap of `G1` past the crossing `⟦A' ▷ A⟧`**: the same at `σ₂` (`crossNatL_squarePaste_comm`,
`pLetterSwap_after_eq`). -/
theorem pLetter_blockCross_hex (P : A ⟶ A) :
    (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)).hom ▷ (P ⊗ₘ 𝟙 (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (squarePaste (whiskerLeftIso (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (crossNatL (𝟙 A') P (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)))).symm ≪≫ whiskerRightIso (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))) (blockInterchange P (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom =
      (squarePaste (pLetterSwapMid P) (whiskerLeftIso (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (crossNatL (𝟙 A') P (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)))).symm ≪≫ whiskerRightIso (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))).hom ≫ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A' ⊗ A))))) ◁ (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)).hom := by
  have h := crossNatL_squarePaste_comm (λ_ (𝟙 A') ≪≫ (ρ_ (𝟙 A')).symm) (λ_ P ≪≫ (ρ_ P).symm) (postNat (tensorFun B) (Iso.prod (λ_ (𝟙 A) ≪≫ (ρ_ (𝟙 A)).symm) (unitSwapIso (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)).symm (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)).symm (blockCrossL A' A' A)).symm :
        (𝟙 A ×ₘ blockCrossL A' A' A) ≫ (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))) ≅ (𝟙 A ×ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))) ≫ (𝟙 A ×ₘ blockCrossL A' A' A)))
  have h₂ := hex_conj_events' (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) h
  rw [pLetterSwap_after_eq] at h₂
  have h' := congrArg Iso.hom h₂
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, squarePaste_hom, Category.assoc] at h'
  have h'' : (pLetterSwapMid P).inv ▷ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ≫ (squarePaste (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)) (whiskerLeftIso (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (crossNatL (𝟙 A') P (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)))).symm ≪≫ whiskerRightIso (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))).symm).hom =
      (squarePaste (whiskerLeftIso (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (crossNatL (𝟙 A') P (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)))).symm ≪≫ whiskerRightIso (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))).symm (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A))).hom ≫ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ◁ ((blockInterchange P (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A)))).inv := by
    simp only [pLetterSwapMid, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv,
      squarePaste_hom, Category.assoc] at h' ⊢
    exact h'
  exact hex_swap_reading h''

end PLayer



section Block

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategory B] {A A' : B}

set_option maxHeartbeats 1000000 in
theorem walkBlock_twoSwaps_aux (S : unitObj B ⟶ A ⊗ A') (N P : A ⟶ A) {Y' : B}
    (Ed : A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))) ⟶ Y') {Z : B} (r : A ⊗ (A' ⊗ (A ⊗ Y')) ⟶ Z) {f : _ ⟶ Z}
    (h : (((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r))))))) : _ ⟶ Z) ⟶ f) :
    ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) ◁ ((pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom))) ≫
      ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (pairCross A A' A (A' ⊗ (A' ⊗ A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom)) ≫
      ((α_ _ _ _).inv ≫ (srcBottomPast S (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))) ≫ (α_ _ _ _).hom) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)) ≫ (α_ _ _ _).hom)))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom)) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P Ed))).hom ▷ r ≫ (α_ _ _ _).hom)))))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (crossNatL (𝟙 A') P (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)))).symm ≪≫ whiskerRightIso (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r) ≫ (α_ _ _ _).hom))))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (pairCross A A' A (A' ⊗ (A' ⊗ A))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (pairCrossNat (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (pairCross A A' A (A' ⊗ (A' ⊗ A)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r)) ≫ (α_ _ _ _).hom)))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P (blockCrossL A' A' A)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r))) ≫ (α_ _ _ _).hom))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A))))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r)) ≫ (α_ _ _ _).hom)))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r) ≫ (α_ _ _ _).hom))))) ≫ h =
      ((α_ _ _ _).inv ≫ (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)).hom ▷ ((blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ≫ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))) ≫ (α_ _ _ _).hom) ≫
      ((pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ ((α_ _ _ _).inv ≫ (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)).hom ▷ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom)) ≫
      ((pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ ((blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom))) ≫
      ((pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom)) ≫
      ((α_ _ _ _).inv ≫ (srcBottomPast S (pairCross A A' A (A' ⊗ (A' ⊗ A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))) ≫ (α_ _ _ _).hom) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)) ≫ (α_ _ _ _).hom)))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom)) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P Ed))).hom ▷ r ≫ (α_ _ _ _).hom)))))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r) ≫ (α_ _ _ _).hom))))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (crossNatL (𝟙 A') P (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)))).symm ≪≫ whiskerRightIso (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r)) ≫ (α_ _ _ _).hom)))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (pairCross A A' A (A' ⊗ (A' ⊗ A))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (pairCrossNat (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (pairCross A A' A (A' ⊗ (A' ⊗ A)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r))) ≫ (α_ _ _ _).hom))) ≫ h := by

  simp only [whiskerLeft_comp, Category.assoc]
  have e' := congrArg (whiskerLeft (lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))))) (congrArg (whiskerLeft (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))))))) (swap_rest_of (tlComp_lift_swap A (tlComp_lift_swap A' (pLetter_pairCross_hex (A' := A') P))) ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r))))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [← reassoc_of% e']
  have e' := congrArg (whiskerLeft (lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))))) (congrArg (whiskerLeft (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))))))) (front_cell_comm (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (crossNatL (𝟙 A') P (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)))).symm ≪≫ whiskerRightIso (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r) ≫ (α_ _ _ _).hom))))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [← reassoc_of% e']
  have e' := congrArg (whiskerLeft (lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))))) (congrArg (whiskerLeft (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))))))) (front_cell_comm (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (pairCross A A' A (A' ⊗ (A' ⊗ A))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (pairCrossNat (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (pairCross A A' A (A' ⊗ (A' ⊗ A)))))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r) ≫ (α_ _ _ _).hom))))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [reassoc_of% e']
  have e' := congrArg (whiskerLeft (lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))))) (congrArg (whiskerLeft (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))))))) (congrArg (whiskerLeft (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A)))))) (swap_rest_of (tlComp_lift_swap A (tlComp_lift_swap A' (pLetter_blockCross_hex (A' := A') P))) ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r))))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [← reassoc_of% e']
  have e' := congrArg (whiskerLeft (lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))))) (congrArg (whiskerLeft (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))))))) (front_cell_comm (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)))) (((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P Ed))).hom ▷ r ≫ (α_ _ _ _).hom)))))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [← reassoc_of% e']
  have e' := congrArg (whiskerLeft (lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))))) (congrArg (whiskerLeft (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))))))) (congrArg (whiskerLeft (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A)))))) (front_cell_comm (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P Ed))).hom ▷ r ≫ (α_ _ _ _).hom)))))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [← reassoc_of% e']
  have e' := congrArg (whiskerLeft (lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))))) (swap_rest_of (tlComp_lift_swap A (tlComp_lift_swap A' (nLetter_pairCross_hex (A' := A') N))) ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [← reassoc_of% e']
  have e' := congrArg (whiskerLeft (lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))))) (front_cell_comm (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)) ≫ (α_ _ _ _).hom)))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [← reassoc_of% e']
  have e' := congrArg (whiskerLeft (lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))))) (front_cell_comm (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))).symm)) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)) ≫ (α_ _ _ _).hom)))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [reassoc_of% e']
  have e' := congrArg (whiskerLeft (lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))))) (congrArg (whiskerLeft (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A)))))) (swap_rest_of (tlComp_lift_swap A (tlComp_lift_swap A' (nLetter_blockCross_hex (A' := A') N))) ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [← reassoc_of% e']
  have e' := swap_rest_of (srcBottomPast_swap S (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A))) ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [← reassoc_of% e']
  have e' := front_cell_comm (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)) (((α_ _ _ _).inv ≫ (srcBottomPast S (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [← reassoc_of% e']
  have e' := front_cell_comm (srcBottomPast S (pairCross A A' A (A' ⊗ (A' ⊗ A)))) (((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [reassoc_of% e']
  have e' := congrArg (whiskerLeft (pairCross A A' A (A' ⊗ (A' ⊗ A)))) (swap_rest_of (srcBottomPast_swap S (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A))) ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))
  simp only [whiskerLeft_comp, Category.assoc] at e'
  rw [← reassoc_of% e']

/-- **The twelve-cell walk block of side B at step 1** (`g1eBSq1Blk202`): three letters `C` (the bottom source `S`),
`N` and `P` pass the two engine swaps `σ₁ = G1e past G2b`, `σ₂ = G1e' past G2a` — the generated chain that moves the
letters first and swaps last equals the chain that swaps first. Three layer identities (`srcBottomPast_swap`,
`nLetter_*_hex`, `pLetter_*_hex` through `tlComp_lift_swap` and `swap_rest_of`) and eight far commutations
(`front_cell_comm`). -/
theorem walkBlock_twoSwaps (S : unitObj B ⟶ A ⊗ A') (N P : A ⟶ A) {Y' : B}
    (Ed : A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))) ⟶ Y') {Z : B} (r : A ⊗ (A' ⊗ (A ⊗ Y')) ⟶ Z) :
    ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) ◁ ((pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom))) ≫
      ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (pairCross A A' A (A' ⊗ (A' ⊗ A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom)) ≫
      ((α_ _ _ _).inv ≫ (srcBottomPast S (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))) ≫ (α_ _ _ _).hom) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)) ≫ (α_ _ _ _).hom)))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom)) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P Ed))).hom ▷ r ≫ (α_ _ _ _).hom)))))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (crossNatL (𝟙 A') P (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)))).symm ≪≫ whiskerRightIso (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r) ≫ (α_ _ _ _).hom))))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (pairCross A A' A (A' ⊗ (A' ⊗ A))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (pairCrossNat (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (pairCross A A' A (A' ⊗ (A' ⊗ A)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r)) ≫ (α_ _ _ _).hom)))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P (blockCrossL A' A' A)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r))) ≫ (α_ _ _ _).hom))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A))))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r)) ≫ (α_ _ _ _).hom)))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r) ≫ (α_ _ _ _).hom))))) =
      ((α_ _ _ _).inv ≫ (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)).hom ▷ ((blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ≫ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))) ≫ (α_ _ _ _).hom) ≫
      ((pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ ((α_ _ _ _).inv ≫ (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)).hom ▷ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom)) ≫
      ((pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ ((blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom))) ≫
      ((pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom)) ≫
      ((α_ _ _ _).inv ≫ (srcBottomPast S (pairCross A A' A (A' ⊗ (A' ⊗ A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))) ≫ (α_ _ _ _).hom) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)) ≫ (α_ _ _ _).hom)))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom)) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P Ed))).hom ▷ r ≫ (α_ _ _ _).hom)))))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r) ≫ (α_ _ _ _).hom))))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (crossNatL (𝟙 A') P (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)))).symm ≪≫ whiskerRightIso (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r)) ≫ (α_ _ _ _).hom)))) ≫
      ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (pairCross A A' A (A' ⊗ (A' ⊗ A))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (pairCrossNat (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (pairCross A A' A (A' ⊗ (A' ⊗ A)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r))) ≫ (α_ _ _ _).hom))) := by
  have H := walkBlock_twoSwaps_aux S N P Ed r (𝟙 _)
  simp only [Category.comp_id] at H
  exact H

/-- `walkBlock_twoSwaps` under six whiskering 1-cells, in the distributed form of the generated statement. -/
theorem walkBlock_twoSwaps_whiskered (S : unitObj B ⟶ A ⊗ A') (N P : A ⟶ A) {Y' : B}
    (Ed : A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))) ⟶ Y') {Z : B} (r : A ⊗ (A' ⊗ (A ⊗ Y')) ⟶ Z)
    {V₀ V₁ V₂ V₃ V₄ V₅ : B} (u₀ : V₀ ⟶ V₁) (u₁ : V₁ ⟶ V₂) (u₂ : V₂ ⟶ V₃) (u₃ : V₃ ⟶ V₄) (u₄ : V₄ ⟶ V₅)
    (u₅ : V₅ ⟶ A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) :
    u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) ◁ ((pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom)))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))) ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (pairCross A A' A (A' ⊗ (A' ⊗ A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))) ≫ (α_ _ _ _).hom)))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)) ≫ (α_ _ _ _).hom))))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom)))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P Ed))).hom ▷ r ≫ (α_ _ _ _).hom))))))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (crossNatL (𝟙 A') P (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)))).symm ≪≫ whiskerRightIso (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r) ≫ (α_ _ _ _).hom)))))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (pairCross A A' A (A' ⊗ (A' ⊗ A))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (pairCrossNat (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (pairCross A A' A (A' ⊗ (A' ⊗ A)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r)) ≫ (α_ _ _ _).hom))))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P (blockCrossL A' A' A)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r))) ≫ (α_ _ _ _).hom)))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A))))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r)) ≫ (α_ _ _ _).hom))))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 (A' ⊗ (A' ⊗ A))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r) ≫ (α_ _ _ _).hom)))))))))) =
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((α_ _ _ _).inv ≫ (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (blockCrossL A' A' A)).hom ▷ ((blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ≫ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))) ≫ (α_ _ _ _).hom)))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ ((α_ _ _ _).inv ≫ (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ blockCrossL A' A' A)).hom ▷ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ ((blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom)))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((pairCross A A' A (A' ⊗ (A' ⊗ A))) ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((α_ _ _ _).inv ≫ (srcBottomPast S (pairCross A A' A (A' ⊗ (A' ⊗ A)))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))))) ≫ (α_ _ _ _).hom)))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (tlComp₂₂ A' (tlComp₂₂ A (crossNatL (𝟙 A') (𝟙 A') N).symm))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)) ≫ (α_ _ _ _).hom))))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (crossNatL (𝟙 A') (𝟙 A) (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N)))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r))) ≫ (α_ _ _ _).hom)))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (pairCrossNat (𝟙 A) (𝟙 A') (𝟙 A) (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))).symm)).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (P ⊗ₘ 𝟙 Y'))) ≫ r)))) ≫ (α_ _ _ _).hom))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P Ed))).hom ▷ r ≫ (α_ _ _ _).hom))))))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (blockInterchange P (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r) ≫ (α_ _ _ _).hom)))))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (pairCross A A' A (A' ⊗ (A' ⊗ A))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))) ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A ⊗ (A' ⊗ (A' ⊗ A))))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (crossNatL (𝟙 A') P (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A)))).symm ≪≫ whiskerRightIso (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A))))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r)) ≫ (α_ _ _ _).hom))))))))) ≫
      u₀ ◁ (u₁ ◁ (u₂ ◁ (u₃ ◁ (u₄ ◁ (u₅ ◁ ((lunitInv (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A))))) ≫ (S ⊗ₘ 𝟙 (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ assoc A A' (A ⊗ (A' ⊗ (A ⊗ (A' ⊗ (A' ⊗ A)))))) ◁ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ N))))))) ◁ ((α_ _ _ _).inv ≫ (tlComp₂₂ A (tlComp₂₂ A' (whiskerLeftIso (pairCross A A' A (A' ⊗ (A' ⊗ A))) (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A, (A' ⊗ (A' ⊗ A)))).symm ≪≫ tlWhisk A (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))) ≪≫ (pairCrossNat (𝟙 A) (𝟙 A') P (𝟙 A' ⊗ₘ (𝟙 A' ⊗ₘ 𝟙 A))).symm ≪≫ whiskerRightIso (tlWhisk A (tlWhisk A' ((tensorFun B).map₂Iso (Iso.prod (Iso.refl P) (((tensorFun B).mapId (A', (A' ⊗ A))).symm ≪≫ tlWhisk A' (((tensorFun B).mapId (A', A)).symm)))))).symm (pairCross A A' A (A' ⊗ (A' ⊗ A)))))).hom ▷ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (blockCrossL A' A (A ⊗ (A' ⊗ (A' ⊗ A)))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ blockCrossL A' A' A))))) ≫ ((𝟙 A ⊗ₘ (𝟙 A' ⊗ₘ (𝟙 A ⊗ₘ Ed))) ≫ r))) ≫ (α_ _ _ _).hom)))))))) := by
  have H := congrArg (whiskerLeft u₀) (congrArg (whiskerLeft u₁) (congrArg (whiskerLeft u₂) (congrArg (whiskerLeft u₃)
    (congrArg (whiskerLeft u₄) (congrArg (whiskerLeft u₅) (walkBlock_twoSwaps S N P Ed r))))))
  simp only [whiskerLeft_comp, Category.assoc] at H ⊢
  exact H


end Block

end BraidedMonoidalBicategory

end Cattrace
