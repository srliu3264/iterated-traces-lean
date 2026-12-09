import Mathlib.CategoryTheory.NatIso

/-!
# The pentagon of Figure 7.2 from its P_C-free residue: the abstract core

The two pentagons of the comparison of the three shadows (Campbell–Ponto, *Iterated traces in 2-categories and
Lefschetz theorems*, Figure 7.2 `fig:compare_3_shadows`, PDF Figure 7.2, and its mirror image; DAG nodes
`lem_compare_3_shadows_pentagon` and `lem_compare_3_shadows_pentagon_right`) have the same formal shape, which this
module isolates and proves (the nodes' steps 5-7; the mirror node's steps 1-7 are "the reduction of
`lem_compare_3_shadows_pentagon` steps 1-6 read through the mirror dictionary"). The content proper to each side —
the explicit rearrangements `ρ'`, `ρ''` of `def_3_fold_twisting_map`'s `γ₁` and the slot-generic straightenings — is in
their residues `lem_compare_3_shadows_rearrangement_compat` and `lem_compare_3_shadows_rearrangement_compat_right`,
which enter here as the hypothesis `hres`.

## The shape

`T` is the category `B(I, I)` of the words (1-cells `I → I`) and their 2-cells; `C` is the hom-category
`B(A ⊗ A*, A ⊗ A*)` of the 1-cells `Z` that can occupy the *slot* (the position of the pair `Z₀ = C* ⊙ C` that `P_C`
cancels). The two *frames* are functors `FA FB : C ⥤ T`: `FA Z` is the word `𝔚_A(Z)` with `Z` in the slot of the
`A`-frame (left pentagon: `W_+ ⊙ R_{A⊗A*}^{-1} ⊙ (Z ⊗ C_1) ⊙ X_M ⊙ b ⊙ E`, the slot under the strands of `C_1`; right
pentagon: `W'_+ ⊙ (1 ⊗ C*_2) ⊙ R_{A⊗A*} ⊙ Z ⊙ X_M ⊙ b ⊙ E_6`, a bare slot), `FB Z` the word `𝔚_B(Z)` with `Z` in the slot
of the `B`-frame (`B3_left ⊙ F(Z) ⊙ B3_right`, `F = − ⊗ (A ⊗ A*)` the pseudofunctor of `def_tensor_with_0_cell`),
and `FA.map π`, `FB.map π` are the 2-cell `π : Z ⇒ Z'` *acting on the slot*: whiskered by the other factors
(`π̂`), resp. carried by `F` (`F(π)^ = (π ⊗ 1)^`). The slot-generic straightening is a family
`Ψ Z : FA Z ≅ FB Z` natural in `Z` (`hΨ`: `π̂ ; Ψ_{Z'} = Ψ_Z ; F(π)^`, the nodes' step 4 (ii), each of its cells being a
constraint 2-cell natural in the 1-cell it transports — `lem_braiding_naturality_2cell_natural`,
`StrongTrans.naturality_naturality`, `lem_tensorator_natural`, `mathlib_associator_unitor_naturality`, Lemma C of
`lem_penumbra_maps_B_natural`). The remaining data are objects `A3 A4 B3 B4 : T` (the nodes `A3, A4, B3, B4` of the
figure, `A5 = FA U` with `U = 1 = U_{A⊗A*}`), the pair `Z₀` and the unit `U` of `C` with the evaluation
`pc = P_C : Z₀ ⇒ U` (`def_dual_pair`), and the cells `gammaT : A3 ⇒ A4` (`γ_T`, the symmetry of `T`),
`pre : A4 ⇒ FA Z₀` (the opening and the assembly `u`), `fcomp : FB Z₀ ≅ B3` (the composition constraint
`F-comp_{C*,C}` of `F` acting on the slot), `eB : FB U ⇒ B4` (`e_B`, removing `F(1)` by the unit constraint and the
unitor) and `rho : A3 ⇒ B3` (`ρ'`, resp. `ρ''`).

The two cancellations of the pentagon are `P_C^{A4} := pre ; P_C^ = pre ≫ FA.map pc : A4 ⇒ A5` (the nodes' (2)) and
`P_C^{B3} := (F-comp⁻¹ ; F(P_C))^ ; e_B = fcomp.inv ≫ FB.map pc ≫ eB : B3 ⇒ B4` (the nodes' (3)).

## The theorem

`compareThreeShadows_pentagon_core`: if `rho = gammaT ≫ pre ≫ (Ψ Z₀).hom ≫ fcomp.hom` (the residue, the P_C-free
equation `ρ = γ_T ; pre ; Ψ_{Z₀} ; F-comp^` of the compat nodes), then
`rho ≫ P_C^{B3} = gammaT ≫ P_C^{A4} ≫ (Ψ U).hom ≫ eB` (the pentagon `ρ ; P_C^{B3} = γ_T ; P_C^{A4} ; Ψ_1 ; e_B`).

**Proof** (the nodes' steps 5-7). Substitute the residue: the left side is
`γ_T ; pre ; Ψ_{Z₀} ; F-comp ; F-comp⁻¹ ; F(P_C)^ ; e_B = γ_T ; pre ; Ψ_{Z₀} ; F(P_C)^ ; e_B` (`Iso.hom_inv_id`); by the
naturality of `Ψ` at `P_C` (step 5: cancelling the pair and then straightening equals straightening with the pair
carried along and cancelling it at the end), `Ψ_{Z₀} ; F(P_C)^ = P_C^ ; Ψ_1`, so the left side is
`γ_T ; (pre ; P_C^) ; Ψ_1 ; e_B` (step 6), the right side. Only the functoriality of the frames and the naturality of
`Ψ` are used; nothing about `P_C` beyond its being a 2-cell `Z₀ ⇒ U` (the nodes' step 8 (a)).

`compareThreeShadows_pentagon_core_natIso` is the same with `Ψ : FA ≅ FB` a natural isomorphism.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory

namespace Cattrace

variable {C : Type u₁} [Category.{v₁} C] {T : Type u₂} [Category.{v₂} T]

/-- **The pentagon from its P_C-free residue** (the abstract core of DAG nodes `lem_compare_3_shadows_pentagon` and
`lem_compare_3_shadows_pentagon_right`, their steps 5-7). Frames `FA FB : C ⥤ T` (the words with a slot, acting on the
slot), a slot-generic family `Ψ Z : FA Z ≅ FB Z` natural in `Z` (`hΨ`), the pair `Z₀`, the unit `U` and `pc = P_C : Z₀ ⟶ U`,
the cells `gammaT : A3 ⟶ A4`, `pre : A4 ⟶ FA Z₀`, `fcomp : FB Z₀ ≅ B3`, `eB : FB U ⟶ B4`, `rho : A3 ⟶ B3`, and the residue
`hres : rho = gammaT ≫ pre ≫ (Ψ Z₀).hom ≫ fcomp.hom`. Then
`rho ≫ (fcomp.inv ≫ FB.map pc ≫ eB) = gammaT ≫ (pre ≫ FA.map pc) ≫ (Ψ U).hom ≫ eB`, i.e.
`ρ ; P_C^{B3} = γ_T ; P_C^{A4} ; Ψ_1 ; e_B` with `P_C^{B3} = (F-comp⁻¹ ; F(P_C))^ ; e_B` and `P_C^{A4} = pre ; P_C^`.

Proof: substitute the residue, cancel `F-comp ; F-comp⁻¹` (`Iso.hom_inv_id_assoc`), and move `P_C` through `Ψ` by
`hΨ pc` (the naturality of the straightening in the slot, step 5): `Ψ_{Z₀} ; F(P_C)^ = P_C^ ; Ψ_U`. -/
theorem compareThreeShadows_pentagon_core (FA FB : C ⥤ T) (Ψ : ∀ Z : C, FA.obj Z ≅ FB.obj Z)
    (hΨ : ∀ {Z Z' : C} (π : Z ⟶ Z'), FA.map π ≫ (Ψ Z').hom = (Ψ Z).hom ≫ FB.map π)
    {Z₀ U : C} (pc : Z₀ ⟶ U) {A3 A4 B3 B4 : T} (gammaT : A3 ⟶ A4) (pre : A4 ⟶ FA.obj Z₀)
    (fcomp : FB.obj Z₀ ≅ B3) (eB : FB.obj U ⟶ B4) (rho : A3 ⟶ B3)
    (hres : rho = gammaT ≫ pre ≫ (Ψ Z₀).hom ≫ fcomp.hom) :
    rho ≫ (fcomp.inv ≫ FB.map pc ≫ eB) = gammaT ≫ (pre ≫ FA.map pc) ≫ (Ψ U).hom ≫ eB := by
  subst hres
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hΨ pc]

/-- The core with the slot-generic straightening given as a natural isomorphism `Ψ : FA ≅ FB` of the frames
(`Ψ.hom.app Z` the straightening at `Z`, `Ψ.hom.naturality` its naturality in the slot). -/
theorem compareThreeShadows_pentagon_core_natIso (FA FB : C ⥤ T) (Ψ : FA ≅ FB)
    {Z₀ U : C} (pc : Z₀ ⟶ U) {A3 A4 B3 B4 : T} (gammaT : A3 ⟶ A4) (pre : A4 ⟶ FA.obj Z₀)
    (fcomp : FB.obj Z₀ ≅ B3) (eB : FB.obj U ⟶ B4) (rho : A3 ⟶ B3)
    (hres : rho = gammaT ≫ pre ≫ Ψ.hom.app Z₀ ≫ fcomp.hom) :
    rho ≫ (fcomp.inv ≫ FB.map pc ≫ eB) = gammaT ≫ (pre ≫ FA.map pc) ≫ Ψ.hom.app U ≫ eB :=
  compareThreeShadows_pentagon_core FA FB Ψ.app (fun π => Ψ.hom.naturality π) pc gammaT pre fcomp eB
    rho hres

end Cattrace
