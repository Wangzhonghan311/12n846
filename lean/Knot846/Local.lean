module
public import Knot846.Exact
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section
/-!
Polynomial orders are taken up to *all* units after inverting X and X-1.
Clear the denominator of a unit and its inverse to recover exactly the
two permitted factors, without assuming any bound on their exponents.
-/
namespace Knot846
open Polynomial

noncomputable def denom : E[X] := X * (X-1)
abbrev Loc := Localization.Away denom
noncomputable def toLoc : E[X] →+* Loc := algebraMap E[X] Loc

theorem denom_ne : denom ≠ 0 := by
  refine mul_ne_zero X_ne_zero ?_
  simpa only [map_one] using X_sub_C_ne_zero (1:E)

scoped instance domainLoc : IsDomain Loc :=
  IsLocalization.Away.isDomain Loc denom_ne

theorem inj_toLoc : Function.Injective toLoc :=
  IsLocalization.injective Loc (powers_le_nonZeroDivisors_of_noZeroDivisors denom_ne)

theorem step_unit : IsUnit (toLoc (X-1)) :=
  IsLocalization.Away.isUnit_of_dvd denom (dvd_mul_left _ _)

theorem unit_numerator {p : E[X]} {n : ℕ} (h : p ∣ denom ^ n) :
    ∃ (r s : ℕ) (a : E), a ≠ 0 ∧ p = C a * X^r * (X-1)^s := by
  rw [denom,mul_pow] at h
  obtain ⟨q,v,hq,hv,rfl⟩ := dvd_mul.mp h
  have h1 : Prime (X-1 : E[X]) := by simpa only [map_one] using prime_X_sub_C (1:E)
  obtain ⟨i,_,hi⟩ := (dvd_prime_pow prime_X n).mp hq
  obtain ⟨j,_,hj⟩ := (dvd_prime_pow h1 n).mp hv
  obtain ⟨u,hu⟩ := ((hi.mul_right v).trans (hj.mul_left _)).symm
  obtain ⟨c,hc,he⟩ := Polynomial.isUnit_iff.mp u.isUnit
  refine ⟨i,j,c,hc.ne_zero,?_⟩
  rw [← hu,he]
  ring

def LocalNorm (a : Loc) : Prop := ∃ h : E[X], Associated (toLoc (h * mirror h)) a

theorem local_to_norm {f : E[X]} (h : LocalNorm (toLoc f)) : NormAway f := by
  obtain ⟨g,u,hu⟩ := h
  obtain ⟨m,p,hp⟩ : ∃ (m : ℕ) (p : E[X]), (u:Loc) * toLoc denom^m = toLoc p :=
    IsLocalization.Away.surj denom (u:Loc)
  obtain ⟨n,q,hq⟩ : ∃ (n : ℕ) (q : E[X]), (↑u⁻¹:Loc) * toLoc denom^n = toLoc q :=
    IsLocalization.Away.surj denom (↑u⁻¹:Loc)
  have hd : p ∣ denom^(m+n) := by
    refine ⟨q,inj_toLoc ?_⟩
    rw [map_mul,← hp,← hq,map_pow,pow_add,mul_mul_mul_comm,Units.mul_inv,one_mul]
  obtain ⟨i,j,c,hc,he⟩ := unit_numerator hd
  refine ⟨m,m,i,j,c,g,hc,?_⟩
  rw [← mul_pow,← he]
  change denom^m * f = p * _
  apply inj_toLoc
  rw [map_mul,map_mul,map_pow,← hu,← hp]
  ring

end Knot846
