module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-! A primitive scaling over a Dedekind domain. This avoids choosing a
uniformizer or assuming that the ring of cyclotomic integers is a PID. -/
namespace Knot846
open Polynomial
open scoped nonZeroDivisors

variable {A E k : Type} [CommRing A] [IsDedekindDomain A]
  [Field E] [Algebra A E] [IsFractionRing A E] [Field k]

theorem primitive_scale (f : A →+* k) (h : E[X]) (h0 : h ≠ 0) :
    ∃ (u : E) (H : A[X]), u ≠ 0 ∧ H.map f ≠ 0 ∧
      H.map (algebraMap A E) = C u * h := by
  classical
  let I := FractionalIdeal.spanFinset A h.support h.coeff
  let P : FractionalIdeal A⁰ E := ↑(RingHom.ker f)
  have hI : I ≠ 0 := by
    obtain ⟨i,hi⟩ := (Polynomial.support_nonempty.mpr h0)
    exact FractionalIdeal.spanFinset_ne_zero.mpr ⟨i,hi,Polynomial.mem_support_iff.mp hi⟩
  have hP : ¬ (1 : FractionalIdeal A⁰ E) ≤ P := by
    intro bad
    exact FractionalIdeal.coeIdeal_ne_one.mpr (by simpa using RingHom.ker_ne_top f)
      (le_antisymm FractionalIdeal.coeIdeal_le_one bad)
  have hchoose : ∃ u ∈ I⁻¹, ∃ j, u * h.coeff j ∉ P := by
    by_contra! hall
    apply hP
    rw [← inv_mul_cancel₀ hI]
    refine FractionalIdeal.mul_le.mpr ?_
    intro u hu y hy
    change y ∈ Submodule.span A (h.coeff '' (h.support : Set ℕ)) at hy
    change u * y ∈ (P : Submodule A E)
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,_,rfl⟩ := hz
      exact hall u hu j
    | zero => rw [mul_zero]; exact (P : Submodule A E).zero_mem
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact (P : Submodule A E).add_mem hx hy
    | smul a x _ hx =>
      rw [mul_smul_comm]
      exact (P : Submodule A E).smul_mem _ hx
  obtain ⟨u,hu,j,hj⟩ := hchoose
  have hi (i : ℕ) : h.coeff i ∈ I := by
    by_cases hci : h.coeff i = 0
    · rw [hci]; exact (I : Submodule A E).zero_mem
    exact Submodule.subset_span ⟨i,Polynomial.mem_support_iff.mpr hci,rfl⟩
  have hLift : C u * h ∈ lifts (algebraMap A E) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    rw [coeff_C_mul]
    have huv := FractionalIdeal.mul_mem_mul hu (hi i)
    rw [inv_mul_cancel₀ hI] at huv
    exact (FractionalIdeal.mem_one_iff _).mp huv
  obtain ⟨H,hH⟩ := hLift
  change H.map (algebraMap A E) = C u * h at hH
  refine ⟨u,H,?_,?_,hH⟩
  · intro he
    apply hj
    rw [he,zero_mul]
    exact (P : Submodule A E).zero_mem
  · intro hf
    apply hj
    have eq := congrArg (fun p : E[X] => p.coeff j) hH
    simp only [coeff_map,coeff_C_mul] at eq
    have hfj := congrArg (fun p : k[X] => p.coeff j) hf
    simp only [coeff_map,coeff_zero] at hfj
    exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨H.coeff j,RingHom.mem_ker.mpr hfj,eq⟩

end Knot846
