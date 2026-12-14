module

public import Knot846.Homology

@[expose] public section

/-! A concrete admissible form and metabolizer for every number of copies.
This checks that the universal obstruction does not have empty hypotheses. -/
namespace Knot846
open Finset

noncomputable def modelForm : Linking :=
  AddMonoidHom.mk' (fun x =>
    AddMonoidHom.mk' (fun y => (coord x).1 * (coord y).2 + (coord x).2 * (coord y).1)
      (by intro y z; simp; ring)) (by
        intro x y
        apply AddMonoidHom.ext
        intro z
        simp
        ring)

theorem model_apply (x y : Presented) :
    modelForm x y = (coord x).1 * (coord y).2 + (coord x).2 * (coord y).1 := rfl

theorem model_good : GoodForm modelForm := by
  refine ⟨fun x y => ?_,fun x hx => ?_,fun x y => ?_⟩
  · rw [model_apply,model_apply]; ring
  · have h1 := hx (coord.symm (0,1))
    have h2 := hx (coord.symm (1,0))
    simp only [model_apply,coord.apply_symm_apply,mul_one,mul_zero,add_zero,zero_add] at h1 h2
    apply coord.injective
    rw [map_zero]
    exact Prod.ext h1 h2
  · have he : (210:F) * 464 = 1 := by decide
    rw [model_apply,model_apply,shift,shift,coord.apply_symm_apply,coord.apply_symm_apply]
    dsimp only [eigenStep]
    calc
      _ = (210 * 464) * ((coord x).1 * (coord y).2 + (coord x).2 * (coord y).1) := by ring
      _ = _ := by rw [he,one_mul]

noncomputable def axisGroup (n : ℕ) : AddSubgroup (GroupN n) where
  carrier := {x | ∀ i, (coord (x i)).2 = 0}
  zero_mem' := by intro i; simp
  add_mem' {x y} hx hy := by intro i; simp [hx i,hy i]
  neg_mem' {x} hx := by intro i; simp [hx i]

theorem axis_stable (n : ℕ) : Stable (axisGroup n) := by
  intro x hx i
  simp [shift,eigenStep,hx i]

theorem axis_metabolic (n : ℕ) : Metabolic modelForm (axisGroup n) := by
  intro x
  constructor
  · intro hx y hy
    exact sum_eq_zero (fun i _ => by simp [model_apply,hx i,hy i])
  · intro h i
    let p := coord.symm (1,0)
    let y : GroupN n := Pi.single i p
    have hy : y ∈ axisGroup n := by
      intro j
      by_cases hj : j = i
      · subst j; simp [y,p]
      · simp [y,Pi.single_eq_of_ne hj]
    have hx := h y hy
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hki => by
      simp [y,Pi.single_eq_of_ne hki])] at hx
    simpa [model_apply,y,p] using hx

theorem not_vacuous (n : ℕ) :
    ∃ B : Linking, GoodForm B ∧ ∃ M : AddSubgroup (GroupN n), Stable M ∧ Metabolic B M :=
  ⟨modelForm,model_good,axisGroup n,axis_stable n,axis_metabolic n⟩
end Knot846
