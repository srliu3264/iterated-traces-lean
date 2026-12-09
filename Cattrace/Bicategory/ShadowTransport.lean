import Cattrace.Bicategory.Shadow

/-!
# Transport of a shadow structure along natural isomorphisms

A shadow structure (Campbell–Ponto, *Iterated traces in 2-categories and Lefschetz theorems*,
Definition 2.12, `literature/iterated_traces-src/iterated_traces.tex` lines 310-333;
`Cattrace.ShadowStructure`) on functors `sh₀ R : B(R, R) → T` transports along natural isomorphisms
`β_R : sh₀ R ≅ sh R`, one for every 0-cell `R`: the isomorphisms
`θ_{M,N} := β_{R, M ⊙ N}⁻¹ ; θ°_{M,N} ; β_{S, N ⊙ M} : sh_R(M ⊙ N) → sh_S(N ⊙ M)` are natural in `M` and
`N` and satisfy the hexagon (axiom (i)) and the two unit triangles (axiom (ii)), so `(sh, θ)` is a
shadow on `B` valued in `T`. This is not in the paper: it is a general fact about Definition 2.12,
an elementary conjugation argument, needed by the DAG node `lem_shadow_either_side` (step 7) to
pass from the mirror-image shadow functor of Proposition 6.11 to the functor with the braiding
before `M`. DAG node `lem_shadow_transport_nat_iso` (proof by agent, three steps).

## Main definitions

* `Cattrace.ShadowStructure.transport S β : ShadowStructure sh`, for `S : ShadowStructure sh₀` and
  `β : ∀ R : B, sh₀ R ≅ sh R`; its `θ M N` is `((β R).app (M ≫ N)).symm ≪≫ S.θ M N ≪≫ (β S').app (N ≫ M)`
  (composition of isomorphisms in diagrammatic order, `≪≫` = "then"), i.e. its `hom` is
  `(β R).inv.app (M ≫ N) ≫ (S.θ M N).hom ≫ (β S').hom.app (N ≫ M)`
  (`transport_θ_hom`). The five axiom fields are proved; nothing is `sorry`.

## Conventions

As in `Cattrace.Bicategory.Shadow`: `B(R, S)` is `R ⟶ S`, `M ⊙ N` is `M ≫ N`, `U_R` is `𝟙 R`, `a`,
`l`, `r` are `α_`, `λ_`, `ρ_`, whiskerings are `◁`, `▷`; composition is diagrammatic, `f ≫ g` =
"`f` then `g`". A natural isomorphism `β_R : sh₀ R ≅ sh R` has components `(β R).hom.app X` and
`(β R).inv.app X`, natural in `X ∈ B(R, R)` (`NatTrans.naturality`).
-/

universe w v u v' u'

open CategoryTheory Bicategory

namespace Cattrace.ShadowStructure

variable {B : Type u} [Bicategory.{w, v} B] {T : Type u'} [Category.{v'} T]
  {sh₀ sh : ∀ R : B, (R ⟶ R) ⥤ T}

/-- The transport of a shadow structure `S` on the functors `sh₀` along natural isomorphisms
`β R : sh₀ R ≅ sh R`, one for every 0-cell `R`: a shadow structure on the functors `sh` whose
isomorphism `θ_{M,N} : sh_R(M ⊙ N) ≅ sh_S(N ⊙ M)` is the conjugate
`β_{R, M ⊙ N}⁻¹ ; θ°_{M,N} ; β_{S, N ⊙ M}` of `θ° = S.θ` (DAG node `lem_shadow_transport_nat_iso`;
a general fact about Definition 2.12 of Campbell–Ponto, not in the paper).

**Proof of the axioms** (the node's three steps; write `β` for the components `(β R).hom.app X`,
`β⁻¹` for `(β R).inv.app X`, and `θ = β⁻¹ ; θ° ; β`).

1. *Naturality* (`θ_naturality_left`, `θ_naturality_right`): for `f : M ⟶ M'`,
   `sh_R(f ▷ N) ; θ_{M',N} = sh_R(f ▷ N) ; β⁻¹ ; θ°_{M',N} ; β = β⁻¹ ; sh₀_R(f ▷ N) ; θ°_{M',N} ; β`
   (naturality of `β_R⁻¹` at `f ▷ N`) `= β⁻¹ ; θ°_{M,N} ; sh₀_S(N ◁ f) ; β` (naturality of `θ°`,
   `S.θ_naturality_left`) `= β⁻¹ ; θ°_{M,N} ; β ; sh_S(N ◁ f)` (naturality of `β_S` at `N ◁ f`)
   `= θ_{M,N} ; sh_S(N ◁ f)`; likewise in the second variable with `S.θ_naturality_right`. In Lean,
   `simp` with `NatTrans.naturality` and the naturality fields of `S`.
2. *Hexagon* (`θ_hexagon`): in both sides of axiom (i) for `θ`, substitute `θ = β⁻¹ ; θ° ; β` and
   move each `sh_X(a)` past the adjacent component of `β_X` by naturality
   (`sh_X(a) ; β⁻¹ = β⁻¹ ; sh₀_X(a)`, `β ; sh_X(a) = sh₀_X(a) ; β`); the inner factors `β ; β⁻¹` at
   the intermediate objects cancel (`Iso.hom_inv_id_app`), leaving `β⁻¹ ; [side of (i) for θ°] ; β`
   on each side, and the two sides of (i) for `θ°` agree by `S.θ_hexagon`.
3. *Unit triangles* (`θ_leftUnitor`, `θ_rightUnitor`): `θ_{M,U} ; sh_A(l_M) = β⁻¹ ; θ°_{M,U} ; β ; sh_A(l_M)
   = β⁻¹ ; θ°_{M,U} ; sh₀_A(l_M) ; β` (naturality of `β_A` at `l_M`) `= β⁻¹ ; sh₀_A(r_M) ; β`
   (`S.θ_leftUnitor`) `= β⁻¹ ; β ; sh_A(r_M) = sh_A(r_M)` (naturality of `β_A` at `r_M`,
   `Iso.inv_hom_id_app`); the second triangle in the same way with `l` and `r` exchanged
   (`S.θ_rightUnitor`). -/
def transport (S : ShadowStructure sh₀) (β : ∀ R : B, sh₀ R ≅ sh R) : ShadowStructure sh where
  θ M N := ((β _).app (M ≫ N)).symm ≪≫ S.θ M N ≪≫ (β _).app (N ≫ M)
  θ_naturality_left := fun {R S'} {M M'} f N => by
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
    rw [NatTrans.naturality_assoc, S.θ_naturality_left_assoc, NatTrans.naturality]
  θ_naturality_right := fun {R S'} M {N N'} g => by
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
    rw [NatTrans.naturality_assoc, S.θ_naturality_right_assoc, NatTrans.naturality]
  θ_hexagon := fun {R S' T'} M N P => by
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
    -- left side: move `sh_T'(a⁻¹)` before `β_T'`, then the hexagon of `S`
    rw [← (β T').hom.naturality (α_ P M N).inv, S.θ_hexagon_assoc]
    -- right side: move `sh_R(a)` past `β_R⁻¹` and `sh_S'(a)` past `β_S'⁻¹`, cancel `β_S' ; β_S'⁻¹`
    rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc, Iso.hom_inv_id_app_assoc]
  θ_leftUnitor := fun {C} M => by
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
    rw [← (β C).hom.naturality (λ_ M).hom, S.θ_leftUnitor_assoc, (β C).hom.naturality (ρ_ M).hom,
      Iso.inv_hom_id_app_assoc]
  θ_rightUnitor := fun {C} M => by
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
    rw [← (β C).hom.naturality (ρ_ M).hom, S.θ_rightUnitor_assoc, (β C).hom.naturality (λ_ M).hom,
      Iso.inv_hom_id_app_assoc]

/-- The isomorphism of the transported shadow structure, on morphisms:
`θ_{M,N} = β_{R, M ⊙ N}⁻¹ ; θ°_{M,N} ; β_{S, N ⊙ M}`, by definition. -/
@[simp]
theorem transport_θ_hom (S : ShadowStructure sh₀) (β : ∀ R : B, sh₀ R ≅ sh R) {R S' : B}
    (M : R ⟶ S') (N : S' ⟶ R) :
    ((S.transport β).θ M N).hom =
      (β R).inv.app (M ≫ N) ≫ (S.θ M N).hom ≫ (β S').hom.app (N ≫ M) :=
  rfl

/-- The inverse of the isomorphism of the transported shadow structure:
`θ_{M,N}⁻¹ = β_{S, N ⊙ M}⁻¹ ; θ°_{M,N}⁻¹ ; β_{R, M ⊙ N}`, by definition. -/
@[simp]
theorem transport_θ_inv (S : ShadowStructure sh₀) (β : ∀ R : B, sh₀ R ≅ sh R) {R S' : B}
    (M : R ⟶ S') (N : S' ⟶ R) :
    ((S.transport β).θ M N).inv =
      (β S').inv.app (N ≫ M) ≫ (S.θ M N).inv ≫ (β R).hom.app (M ≫ N) := by
  show ((β S').inv.app (N ≫ M) ≫ (S.θ M N).inv) ≫ (β R).hom.app (M ≫ N) = _
  rw [Category.assoc]

end Cattrace.ShadowStructure
