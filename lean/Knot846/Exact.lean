module

public import Knot846.Cyclotomic

@[expose] public section

/-! A specific field and a specific involution, with no field hypotheses
required of the caller. This module itself does not use compiler reflection. -/
namespace Knot846
open Polynomial IsCyclotomicExtension

abbrev E := CyclotomicField 701 ℚ

scoped instance cyc : IsCyclotomicExtension {701} ℚ E := by
  have h := CyclotomicField.isCyclotomicExtension 701 ℚ
  have he : CyclotomicField.algebra 701 ℚ = (inferInstance : Algebra ℚ E) := Subsingleton.elim _ _
  rw [he] at h
  exact h

noncomputable local instance : SMul ℚ E := (inferInstance : Algebra ℚ E).toSMul

noncomputable def ξ : E := zeta 701 ℚ E
theorem ξ_primitive : IsPrimitiveRoot ξ 701 := zeta_spec 701 ℚ E
noncomputable def conjugate : E ≃ₐ[ℚ] E :=
  (autEquivPow E (cyclotomic.irreducible_rat (show 0 < 701 by decide))).symm (-1)

noncomputable scoped instance complexConj : StarRing E where
  star := conjugate
  star_involutive x := by
    have h : conjugate * conjugate = 1 := by
      unfold conjugate
      rw [← _root_.map_mul,neg_mul_neg,one_mul,_root_.map_one]
    rw [← AlgEquiv.mul_apply,h,AlgEquiv.one_apply]
  star_add x y := _root_.map_add conjugate x y
  star_mul x y := by rw [_root_.map_mul,mul_comm]

theorem ξ_star : star ξ * ξ = 1 := by
  have h : conjugate ξ = ξ ^ 700 := by
    unfold conjugate ξ
    rw [autEquivPow_symm_apply_zeta]
    rfl
  change conjugate ξ * ξ = 1
  rw [h,← pow_succ]
  exact ξ_primitive.pow_eq_one

/-- Kernel-checked implication, before the finite Boolean test is evaluated. -/
theorem exact_of_arithmetic (ha : Arithmetic) {n : ℕ} (hn : 0 < n)
    (L : Submodule F (Space n)) (hi : Invariant L) (hl : SelfDual L) :
    ∃ z ∈ L, productPoly ξ z ≠ 0 ∧ ¬NormAway (productPoly ξ z) :=
  obstruction_charZero_of_arithmetic ha ξ_primitive ξ_star hn L hi hl

end Knot846
