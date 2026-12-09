import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp
import Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotCompFirst

/-!
# The braiding at a two-letter word whose FIRST letter is closed

The first-slot mirror of TB's `braidNat_two_close_three` (`Cattrace.Bicategory.Monoidal.Weak.ThreeBlockCells.BraidNatSlotComp`, section
TwoLetterClosed), as G1 hand SU's `BraidNatSlotCompFirst` is of `braidNat_two_open_five`: in the two-letter word `(g ⊗ U_X) ⊙ (k ⊗ f)` (the carried
closing word `g` and the evaluations `k`, `f` of the two blocks) the FIRST slot's letters `g ⊙ k` are closed by `θ : g ⊙ k ≅ v₁ ⊙ v₂ ⊙ v₃ ⊙ v₄ ⊙ v₅`
(`closeOpen`: three associators, the pair of evaluations, `L_I`). The two distributions are TB's SAME generic bundles with the slot roles exchanged —
before the braiding `botCloseGen f g k v θ : (g ⊗ U_X) ⊙ (k ⊗ f) ≅ ((v₁ ⊙ v₂ ⊙ v₃) ⊗ U_X) ⊙ (v₄ ⊗ f) ⊙ (v₅ ⊗ U_{X'})` (the cells of `omegaBotTail` after
`strandShiftFirst`, up to `evalTail`) and after it `topCloseGen f g k v θ : (U_X ⊗ g) ⊙ (f ⊗ k) ≅ (U_X ⊗ (v₁ ⊙ v₂ ⊙ v₃)) ⊙ (f ⊗ v₄) ⊙ (U_{X'} ⊗ v₅)` (the cells of
`omegaTopTail` after `strandShiftSecond`) — but the braiding's letter cells are those with the closed letters in the first slot (`threeLetterNatFirst`), so
the lemma is new: each of its ten stages uses the first-slot brick where TB's uses the second-slot one, and the nestings of `squarePaste` are mirrored.
Registry: `lean/.sandbox/G2/residue_design/BRICKS.md`, section G4 (TT2). Users: the E-level of transport (B)'s closing half (`stbs_transportB_close_weak`,
`Weak.ShadowThreeBlockSwapsCompose.TransportTop`, at `(f, g, k) = (E'_R, U_{P'} ⊗ φ_S, E'_P)`, `θ = closeOpen dP dS`, through TB's instance identities
`omegaTopTail_hom_topCloseGen` / `omegaBotTail_hom_botCloseGen` at `(dP, dR, dS)`) and of the upper (A°)'s closing half (`stbsm_transportBot_close_weak`).
The two reoriented bricks `braidNat_tensorIdCompRight_merge`, `braidNat_tensorRightComp_merge` complete SU's six first-slot reorientations.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped Pseudofunctor.StrongTrans
open scoped Cattrace.MonoidalBicategory

namespace Cattrace.BraidedMonoidalBicategory

open MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] [BraidedMonoidalBicategoryStructWeak B]

section ReorientedFirstMerge

variable {X X' Y Y' Y'' : B}

/-- Mirror of `braidNat_tensorIdCompLeft_merge`: the composite `g ⊙ h` in the FIRST slot, `tensorIdCompLeft` absorbed. -/
theorem braidNat_tensorIdCompRight_merge (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (squarePaste (braidNat g (𝟙 X)) (braidNat h f)).hom ≫ braid Y X ◁ (tensorIdCompLeft f g h).hom =
      (tensorIdCompRight f g h).hom ▷ braid Y'' X' ≫ (braidNat (g ≫ h) f).hom := by
  rw [braidNat_tensorIdCompRight_hom]; simp only [hom_inv_whiskerRight_assoc]

/-- Mirror of `braidNat_tensorLeftComp_merge`: the composite `g ⊙ h` in the FIRST slot against the unit, `tensorLeftComp` absorbed. -/
theorem braidNat_tensorRightComp_merge (X : B) (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    (squarePaste (braidNat g (𝟙 X)) (braidNat h (𝟙 X))).hom ≫ braid Y X ◁ (tensorLeftComp X g h).hom =
      (tensorRightComp g h X).hom ▷ braid Y'' X ≫ (braidNat (g ≫ h) (𝟙 X)).hom := by
  rw [braidNat_tensorRightComp_hom]; simp only [hom_inv_whiskerRight_assoc]

end ReorientedFirstMerge

section TwoLetterClosedFirst

variable {X X' Y Y' Y'' Y₁ Y₂ Y₃ Y₄ : B} (f : X ⟶ X') (g : Y ⟶ Y') (k : Y' ⟶ Y'')
  (v₁ : Y ⟶ Y₁) (v₂ : Y₁ ⟶ Y₂) (v₃ : Y₂ ⟶ Y₃) (v₄ : Y₃ ⟶ Y₄) (v₅ : Y₄ ⟶ Y'')
  (θ : g ≫ k ≅ v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅)

/-- The braiding's cells at the three letters of the closed word in the FIRST slot, pasted (`squarePaste`, right-nested): the mirror of TB's
`threeLetterNat`. -/
def threeLetterNatFirst :
    (((v₁ ≫ v₂ ≫ v₃) ⊗ₘ 𝟙 X) ≫ (v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X')) ≫ braid Y'' X' ≅ braid Y X ≫ ((𝟙 X ⊗ₘ (v₁ ≫ v₂ ≫ v₃)) ≫ (f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅)) :=
  squarePaste (braidNat (v₁ ≫ v₂ ≫ v₃) (𝟙 X)) (squarePaste (braidNat v₄ f) (braidNat v₅ (𝟙 X')))

/-- `topCloseGen` as the plain chain of its ten cells (seven tensorator cells, two associators of `⊙`; `tensorLeftComp₃` as its two merges): the
mirror of TB's `botCloseGen_hom`, with TB's own letters. -/
theorem topCloseGen_hom :
    (topCloseGen f g k v₁ v₂ v₃ v₄ v₅ θ).hom = (tensorIdCompLeft f g k).hom ≫ (tensorFun B).map₂ (𝟙 f ×ₘ θ.hom) ≫ (tensorIdCompLeft f v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)).inv ≫ (𝟙 X ⊗ₘ v₁) ◁ (tensorIdCompLeft f v₂ (v₃ ≫ v₄ ≫ v₅)).inv ≫ (𝟙 X ⊗ₘ v₁) ◁ ((𝟙 X ⊗ₘ v₂) ◁ (tensorIdCompLeft f v₃ (v₄ ≫ v₅)).inv) ≫ (𝟙 X ⊗ₘ v₁) ◁ ((𝟙 X ⊗ₘ v₂) ◁ ((𝟙 X ⊗ₘ v₃) ◁ (compTensorLeftId f v₄ v₅).inv)) ≫ (𝟙 X ⊗ₘ v₁) ◁ (α_ (𝟙 X ⊗ₘ v₂) (𝟙 X ⊗ₘ v₃) ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅))).inv ≫ (𝟙 X ⊗ₘ v₁) ◁ ((tensorLeftComp X v₂ v₃).hom ▷ ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅))) ≫ (α_ (𝟙 X ⊗ₘ v₁) (𝟙 X ⊗ₘ (v₂ ≫ v₃)) ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅))).inv ≫ (tensorLeftComp X v₁ (v₂ ≫ v₃)).hom ▷ ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅))
:= by
  simp only [topCloseGen, tensorLeftComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom]
  bicategory

private theorem mstage1 :
    (squarePaste (braidNat g (𝟙 X)) (braidNat k f)).hom ≫ braid Y X ◁ ((tensorIdCompLeft f g k).hom) = ((tensorIdCompRight f g k).hom) ▷ braid Y'' X' ≫ (braidNat (g ≫ k) f).hom
:=
  braidNat_tensorIdCompRight_merge f g k

private theorem mstage2 :
    (braidNat (g ≫ k) f).hom ≫ braid Y X ◁ ((tensorFun B).map₂ (𝟙 f ×ₘ θ.hom)) = ((tensorFun B).map₂ (θ.hom ×ₘ 𝟙 f)) ▷ braid Y'' X' ≫ (braidNat (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅) f).hom
:=
  (braidNat_natural θ.hom (𝟙 f)).symm

private theorem mstage3 :
    (braidNat (v₁ ≫ v₂ ≫ v₃ ≫ v₄ ≫ v₅) f).hom ≫ braid Y X ◁ ((tensorIdCompLeft f v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)).inv) = ((tensorIdCompRight f v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)).inv) ▷ braid Y'' X' ≫ (squarePaste (braidNat v₁ (𝟙 X)) (braidNat (v₂ ≫ v₃ ≫ v₄ ≫ v₅) f)).hom
:=
  braidNat_tensorIdCompRight_split f v₁ (v₂ ≫ v₃ ≫ v₄ ≫ v₅)

private theorem mstage4 :
    (squarePaste (braidNat v₁ (𝟙 X)) (braidNat (v₂ ≫ v₃ ≫ v₄ ≫ v₅) f)).hom ≫ braid Y X ◁ ((𝟙 X ⊗ₘ v₁) ◁ (tensorIdCompLeft f v₂ (v₃ ≫ v₄ ≫ v₅)).inv) = ((v₁ ⊗ₘ 𝟙 X) ◁ (tensorIdCompRight f v₂ (v₃ ≫ v₄ ≫ v₅)).inv) ▷ braid Y'' X' ≫ (squarePaste (braidNat v₁ (𝟙 X)) (squarePaste (braidNat v₂ (𝟙 X)) (braidNat (v₃ ≫ v₄ ≫ v₅) f))).hom
:=
  squarePaste_conjSecond _ _ _ _ _ (braidNat_tensorIdCompRight_split f v₂ (v₃ ≫ v₄ ≫ v₅))

private theorem mstage5 :
    (squarePaste (braidNat v₁ (𝟙 X)) (squarePaste (braidNat v₂ (𝟙 X)) (braidNat (v₃ ≫ v₄ ≫ v₅) f))).hom ≫ braid Y X ◁ ((𝟙 X ⊗ₘ v₁) ◁ ((𝟙 X ⊗ₘ v₂) ◁ (tensorIdCompLeft f v₃ (v₄ ≫ v₅)).inv)) = ((v₁ ⊗ₘ 𝟙 X) ◁ ((v₂ ⊗ₘ 𝟙 X) ◁ (tensorIdCompRight f v₃ (v₄ ≫ v₅)).inv)) ▷ braid Y'' X' ≫ (squarePaste (braidNat v₁ (𝟙 X)) (squarePaste (braidNat v₂ (𝟙 X)) (squarePaste (braidNat v₃ (𝟙 X)) (braidNat (v₄ ≫ v₅) f)))).hom
:=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (braidNat_tensorIdCompRight_split f v₃ (v₄ ≫ v₅)))

private theorem mstage6 :
    (squarePaste (braidNat v₁ (𝟙 X)) (squarePaste (braidNat v₂ (𝟙 X)) (squarePaste (braidNat v₃ (𝟙 X)) (braidNat (v₄ ≫ v₅) f)))).hom ≫ braid Y X ◁ ((𝟙 X ⊗ₘ v₁) ◁ ((𝟙 X ⊗ₘ v₂) ◁ ((𝟙 X ⊗ₘ v₃) ◁ (compTensorLeftId f v₄ v₅).inv))) = ((v₁ ⊗ₘ 𝟙 X) ◁ ((v₂ ⊗ₘ 𝟙 X) ◁ ((v₃ ⊗ₘ 𝟙 X) ◁ (compTensorRightId f v₄ v₅).inv))) ▷ braid Y'' X' ≫ (squarePaste (braidNat v₁ (𝟙 X)) (squarePaste (braidNat v₂ (𝟙 X)) (squarePaste (braidNat v₃ (𝟙 X)) (squarePaste (braidNat v₄ f) (braidNat v₅ (𝟙 X')))))).hom
:=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjSecond _ _ _ _ _ (braidNat_compTensorRightId_split f v₄ v₅)))

private theorem mstage7 :
    (squarePaste (braidNat v₁ (𝟙 X)) (squarePaste (braidNat v₂ (𝟙 X)) (squarePaste (braidNat v₃ (𝟙 X)) (squarePaste (braidNat v₄ f) (braidNat v₅ (𝟙 X')))))).hom ≫ braid Y X ◁ ((𝟙 X ⊗ₘ v₁) ◁ (α_ (𝟙 X ⊗ₘ v₂) (𝟙 X ⊗ₘ v₃) ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅))).inv) = ((v₁ ⊗ₘ 𝟙 X) ◁ (α_ (v₂ ⊗ₘ 𝟙 X) (v₃ ⊗ₘ 𝟙 X) ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X'))).inv) ▷ braid Y'' X' ≫ (squarePaste (braidNat v₁ (𝟙 X)) (squarePaste (squarePaste (braidNat v₂ (𝟙 X)) (braidNat v₃ (𝟙 X))) (squarePaste (braidNat v₄ f) (braidNat v₅ (𝟙 X'))))).hom
:=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_nest_hom _ _ _)

private theorem mstage8 :
    (squarePaste (braidNat v₁ (𝟙 X)) (squarePaste (squarePaste (braidNat v₂ (𝟙 X)) (braidNat v₃ (𝟙 X))) (squarePaste (braidNat v₄ f) (braidNat v₅ (𝟙 X'))))).hom ≫ braid Y X ◁ ((𝟙 X ⊗ₘ v₁) ◁ ((tensorLeftComp X v₂ v₃).hom ▷ ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅)))) = ((v₁ ⊗ₘ 𝟙 X) ◁ ((tensorRightComp v₂ v₃ X).hom ▷ ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X')))) ▷ braid Y'' X' ≫ (squarePaste (braidNat v₁ (𝟙 X)) (squarePaste (braidNat (v₂ ≫ v₃) (𝟙 X)) (squarePaste (braidNat v₄ f) (braidNat v₅ (𝟙 X'))))).hom
:=
  squarePaste_conjSecond _ _ _ _ _ (squarePaste_conjFirst _ _ _ _ _ (braidNat_tensorRightComp_merge X v₂ v₃))

private theorem mstage9 :
    (squarePaste (braidNat v₁ (𝟙 X)) (squarePaste (braidNat (v₂ ≫ v₃) (𝟙 X)) (squarePaste (braidNat v₄ f) (braidNat v₅ (𝟙 X'))))).hom ≫ braid Y X ◁ ((α_ (𝟙 X ⊗ₘ v₁) (𝟙 X ⊗ₘ (v₂ ≫ v₃)) ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅))).inv) = ((α_ (v₁ ⊗ₘ 𝟙 X) ((v₂ ≫ v₃) ⊗ₘ 𝟙 X) ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X'))).inv) ▷ braid Y'' X' ≫ (squarePaste (squarePaste (braidNat v₁ (𝟙 X)) (braidNat (v₂ ≫ v₃) (𝟙 X))) (squarePaste (braidNat v₄ f) (braidNat v₅ (𝟙 X')))).hom
:=
  squarePaste_nest_hom _ _ _

private theorem mstage10 :
    (squarePaste (squarePaste (braidNat v₁ (𝟙 X)) (braidNat (v₂ ≫ v₃) (𝟙 X))) (squarePaste (braidNat v₄ f) (braidNat v₅ (𝟙 X')))).hom ≫ braid Y X ◁ ((tensorLeftComp X v₁ (v₂ ≫ v₃)).hom ▷ ((f ⊗ₘ v₄) ≫ (𝟙 X' ⊗ₘ v₅))) = ((tensorRightComp v₁ (v₂ ≫ v₃) X).hom ▷ ((v₄ ⊗ₘ f) ≫ (v₅ ⊗ₘ 𝟙 X'))) ▷ braid Y'' X' ≫ (squarePaste (braidNat (v₁ ≫ v₂ ≫ v₃) (𝟙 X)) (squarePaste (braidNat v₄ f) (braidNat v₅ (𝟙 X')))).hom
:=
  squarePaste_conjFirst _ _ _ _ _ (braidNat_tensorRightComp_merge X v₁ (v₂ ≫ v₃))

/-- **The braiding at a two-letter word whose FIRST letter is closed** (the mirror of TB's `braidNat_two_close_three`). The pasting of
`b_{(g, U_X)}`, `b_{(k, f)}` followed by the distribution of the closed word after the braiding (`topCloseGen f g k v θ`, the second slot there) equals
the distribution before the braiding (`botCloseGen f g k v θ`, the first slot) followed by the pasting of the three letter cells with the closed letters
in the first slot (`threeLetterNatFirst`): `θ` crosses the braiding by `braidNat_natural`, and each tensorator cell of the two distributions is one
first-slot brick (`braidNat_tensorIdCompRight_merge/_split`, `braidNat_compTensorRightId_split`, `braidNat_tensorRightComp_merge` twice for
`tensorRightComp₃`). The content of the E-level of transport (B)'s closing half (`stbs_transportB_close_weak`, with `(f, g, k) = (E'_R, U_{P'} ⊗ φ_S, E'_P)`,
`θ = closeOpen dP dS`, the letters `(ψ, U)`, `(E'_P ⊗ E'_S, E'_R)`, `(L_I, U)` those of `swapTopBlock`, `stbs_tgtNat E'_P E'_S E'_R` and `unitSwapTopSuf`) and
of the upper (A°)'s (`stbsm_transportBot_close_weak`). -/
theorem braidNat_two_close_three_first :
    (squarePaste (braidNat g (𝟙 X)) (braidNat k f)).hom ≫ braid Y X ◁ (topCloseGen f g k v₁ v₂ v₃ v₄ v₅ θ).hom = (botCloseGen f g k v₁ v₂ v₃ v₄ v₅ θ).hom ▷ braid Y'' X' ≫ (threeLetterNatFirst f v₁ v₂ v₃ v₄ v₅).hom
:= by
  rw [topCloseGen_hom]
  simp only [whiskerLeft_comp]
  rw [reassoc_of% mstage1 f g k, reassoc_of% mstage2 f g k v₁ v₂ v₃ v₄ v₅ θ, reassoc_of% mstage3 f v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage4 f v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage5 f v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage6 f v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage7 f v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage8 f v₁ v₂ v₃ v₄ v₅, reassoc_of% mstage9 f v₁ v₂ v₃ v₄ v₅, mstage10 f v₁ v₂ v₃ v₄ v₅]
  simp only [botCloseGen, threeLetterNatFirst, tensorRightComp₃, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, comp_whiskerRight, Category.assoc]
  bicategory

/-- `braidNat_two_close_three_first` solved for the inverse of the two-letter pasting (the direction of (s4) and of the intrinsic swap's E-level
cells). -/
theorem braidNat_two_close_three_first_inv :
    (squarePaste (braidNat g (𝟙 X)) (braidNat k f)).inv ≫ (botCloseGen f g k v₁ v₂ v₃ v₄ v₅ θ).hom ▷ braid Y'' X' = braid Y X ◁ (topCloseGen f g k v₁ v₂ v₃ v₄ v₅ θ).hom ≫ (threeLetterNatFirst f v₁ v₂ v₃ v₄ v₅).inv
:= by
  rw [Iso.inv_comp_eq, ← Category.assoc, braidNat_two_close_three_first, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end TwoLetterClosedFirst

end Cattrace.BraidedMonoidalBicategory
