module

public import Knot846.Parity
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Star.Basic

@[expose] public section

/-! A general fixed-point obstruction for a polynomial over a field with
an involution. No assumptions on the degree or nonzero constant term of h. -/
namespace Knot846
open Polynomial
variable {k : Type} [Field k] [StarRing k]

noncomputable def mirror (h : k[X]) := (h.map (starRingEnd k)).reverse

theorem mirror_mul (f g : k[X]) : mirror (f*g) = mirror f * mirror g := by
  rw [mirror,Polynomial.map_mul,reverse_mul_of_domain]
  rfl

theorem mirror_pow (f : k[X]) (n : ℕ) : mirror (f^n) = mirror f ^ n := by
  induction n with
  | zero => simp [mirror,reverse]
  | succ n ih => rw [pow_succ,mirror_mul,ih,pow_succ]

theorem mirror_fixed_linear (t : k) (ht : star t * t = 1) :
    mirror (X - C t) = C (-star t) * (X - C t) := by
  rw [mirror, Polynomial.map_sub, map_X, map_C, starRingEnd_apply, reverse,
    natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one,
    mul_sub, ← C_mul, neg_mul, ht]
  simp [sub_eq_add_neg,add_comm]

theorem mirror_nonroot {t : k} (ht : star t * t = 1) {f : k[X]}
    (hf : ¬f.IsRoot t) : ¬(mirror f).IsRoot t := by
  have hne : star t ≠ 0 := left_ne_zero_of_mul_eq_one ht
  let _ := invertibleOfNonzero hne
  have hr := eval₂_reverse_eq_zero_iff (RingHom.id k) (star t) (f.map (starRingEnd k))
  rw [eval₂_id,eval₂_id,invOf_eq_inv,inv_eq_of_mul_eq_one_right ht] at hr
  have ha := eval_map_apply (p := f) (starRingEnd k) t
  rw [starRingEnd_apply,starRingEnd_apply] at ha
  rw [IsRoot.def,mirror,hr,ha]
  exact star_ne_zero.mpr hf

theorem mirror_multiplicity (t : k) (ht : star t * t = 1) (f : k[X]) (hf : f ≠ 0) :
    rootMultiplicity t (mirror f) = rootMultiplicity t f := by
  obtain ⟨g,hg,hng⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf t
  have hgn := mirror_nonroot ht (mt dvd_iff_isRoot.mpr hng)
  have hn : mirror f ≠ 0 := by
    rw [mirror,ne_eq,reverse_eq_zero]
    exact (Polynomial.map_ne_zero_iff (starRingEnd k).injective).mpr hf
  have he : mirror f = C ((-star t)^rootMultiplicity t f) *
      (X-C t)^rootMultiplicity t f * mirror g := by
    calc
      mirror f = mirror ((X-C t)^rootMultiplicity t f * g) := congrArg mirror hg
      _ = _ := by rw [mirror_mul,mirror_pow,mirror_fixed_linear t ht,mul_pow,C_pow]
  have hconst := pow_ne_zero (rootMultiplicity t f)
    (neg_ne_zero.mpr (left_ne_zero_of_mul_eq_one ht))
  rw [he] at hn ⊢
  rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero hgn,add_zero,
    rootMultiplicity_C_mul hconst,rootMultiplicity_X_sub_C_pow]

/-- Clear arbitrary powers of X and X-1 on either side of the norm identity.
In particular all Laurent normalizations and all nonzero constants are allowed. -/
def NormAway (f : k[X]) : Prop :=
  ∃ (a b c d : ℕ) (u : k) (h : k[X]), u ≠ 0 ∧
    (X^a * (X-1)^b) * f = (C u * X^c * (X-1)^d) * (h * mirror h)

theorem norm_even {t : k} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht : star t * t = 1)
    {f : k[X]} (hf : f ≠ 0) (hN : NormAway f) :
    (rootMultiplicity t f : Bit) = 0 := by
  obtain ⟨a,b,c,d,u,h,hu,eq⟩ := hN
  have hn1 : ¬((X^a * (X-1)^b : k[X]).IsRoot t) := by
    rw [IsRoot.def,eval_mul,eval_pow,eval_pow,eval_sub,eval_X,eval_one]
    exact mul_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ (sub_ne_zero.mpr ht1))
  have hn2 : ¬((C u * X^c * (X-1)^d : k[X]).IsRoot t) := by
    rw [IsRoot.def,eval_mul,eval_mul,eval_C,eval_pow,eval_pow,eval_sub,eval_X,eval_one]
    exact mul_ne_zero (mul_ne_zero hu (pow_ne_zero _ ht0)) (pow_ne_zero _ (sub_ne_zero.mpr ht1))
  have hleft : (X^a * (X-1)^b) * f ≠ 0 := mul_ne_zero
    (fun hzero => hn1 (by rw [hzero,IsRoot.def,eval_zero])) hf
  have hright := hleft
  rw [eq] at hright
  have hprod := right_ne_zero_of_mul hright
  have hne := left_ne_zero_of_mul hprod
  have hh := congrArg (rootMultiplicity t) eq
  rw [rootMultiplicity_mul hleft,rootMultiplicity_eq_zero hn1,zero_add,
    rootMultiplicity_mul hright,rootMultiplicity_eq_zero hn2,zero_add,
    rootMultiplicity_mul hprod,mirror_multiplicity t ht h hne] at hh
  rw [hh,Nat.cast_add,← two_mul,show (2 : Bit) = 0 by decide,zero_mul]

end Knot846
