module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
The two-coordinate reduction, without a dimension argument.
All supports and counts in this file are unbounded in the number of copies.
-/
namespace Knot846
open Finset
instance prime701 : Fact (Nat.Prime 701) := ⟨by norm_num⟩
abbrev F := ZMod 701
abbrev Bit := ZMod 2
abbrev Vec (n : ℕ) := Fin n → F
abbrev Space (n : ℕ) := Vec n × Vec n

variable {n : ℕ}

def wt (a : F) : Bit := if a = 0 then 0 else 1

theorem wt_zero : wt 0 = 0 := by simp [wt]
theorem wt_ne {a : F} (h : a ≠ 0) : wt a = 1 := by simp [wt, h]

/-- An odd number of identical summands adds to that summand, and
a nonconstant affine coordinate takes each of the 700 nonzero values once. -/
theorem avg (a b : F) :
    (∑ c : F, wt (a + c * b)) = if b = 0 then wt a else 0 := by
  have hc : (Fintype.card F : Bit) = 1 := by rw [ZMod.card]; decide
  by_cases hb : b = 0
  · simp only [hb, mul_zero, add_zero, ite_true, sum_const, card_univ,
      nsmul_eq_mul, hc, one_mul]
  have h (c : F) : wt (a + c * b) = (1 : Bit) - (if c = -a / b then 1 else 0) := by
    have he : a + c * b = 0 ↔ c = -a / b := by
      rw [eq_div_iff hb, add_comm, add_eq_zero_iff_eq_neg]
    simp only [wt, he]
    split <;> simp
  simp only [ite_eq_right hb, h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hc,
    one_mul, Fintype.sum_ite_eq', sub_self]

def EvenOn (C : Submodule F (Vec n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ C, ∑ i ∈ S, wt (x i) = 0

theorem eraseSupport {C : Submodule F (Vec n)} {S : Finset (Fin n)}
    (h : EvenOn C S) {v : Vec n} (hv : v ∈ C) :
    EvenOn C (S.filter fun i => v i = 0) := by
  intro x hx
  rw [sum_filter]
  simp_rw [← avg]
  rw [sum_comm]
  refine sum_eq_zero fun c _ => ?_
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    h (x + c • v) (C.add_mem hx (C.smul_mem c hv))

/-- A coordinate that occurs must be repeated proportionally. Restrict to
a smallest coordinate set through i on which all words have even weight. -/
theorem proportional {C : Submodule F (Vec n)} (h : EvenOn C univ)
    (i : Fin n) {x : Vec n} (hx : x ∈ C) (hi : x i ≠ 0) :
    ∃ j : Fin n, i ≠ j ∧ ∃ d : F, d ≠ 0 ∧ ∀ y ∈ C, y j = d * y i := by
  classical
  let good := univ.powerset.filter fun S => i ∈ S ∧ EvenOn C S
  have hmem (S : Finset (Fin n)) : S ∈ good ↔ i ∈ S ∧ EvenOn C S := by
    simp [good]
  obtain ⟨S,hS,hmin⟩ := exists_min_image good Finset.card
    ⟨univ,(hmem _).mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨hiS,he⟩ := (hmem _).mp hS
  have hex : ∃ j ∈ S, j ≠ i ∧ x j ≠ 0 := by
    by_contra! hno
    have hv := he x hx
    rw [sum_eq_single_of_mem i hiS (fun j hj hji => by rw [hno j hj hji, wt_zero]),
      wt_ne hi] at hv
    exact one_ne_zero hv
  obtain ⟨j,hj,hji,hxj⟩ := hex
  have hk (v : Vec n) (hv : v ∈ C) (hvi : v i = 0) : v j = 0 := by
    by_contra hvj
    let T := S.filter fun k => v k = 0
    have hT : T ∈ good := (hmem _).mpr ⟨mem_filter.mpr ⟨hiS,hvi⟩,eraseSupport he hv⟩
    have hs : T ⊂ S := ⟨filter_subset _ _,fun bad => hvj (mem_filter.mp (bad hj)).2⟩
    exact (not_lt_of_ge (hmin T hT)) (card_lt_card hs)
  refine ⟨j,hji.symm,x j / x i,div_ne_zero hxj hi,?_⟩
  intro y hy
  have hh := hk (y - (y i / x i) • x)
    (C.sub_mem hy (C.smul_mem _ hx)) (by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi, sub_self])
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at hh
  rw [hh]
  ring

/-- Word supported on an ordered pair of distinct coordinates. -/
def two (i j : Fin n) (a b : F) : Vec n :=
  fun k => if k = i then a else if k = j then b else 0

@[simp] theorem two_fst (i j : Fin n) (a b : F) : two i j a b i = a := by simp [two]
theorem two_snd {i j : Fin n} (h : i ≠ j) (a b : F) : two i j a b j = b := by
  simp [two,h.symm]
theorem two_other {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j) (a b : F) :
    two i j a b k = 0 := by simp [two,hi,hj]

theorem sum_pair {G : Type} [AddCommMonoid G] (f : Fin n → G)
    {i j : Fin n} (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    ∑ k, f k = f i + f j := by
  rw [← add_sum_erase _ f (mem_univ i)]
  rw [sum_eq_single_of_mem j (mem_erase.mpr ⟨hij.symm,mem_univ _⟩)
    (fun k hk hkj => h k (mem_erase.mp hk).1 hkj)]

/-- A two-place word in an even code forces every word of that code
to have the same ratio on the pair. -/
theorem pair_ratio {C : Submodule F (Vec n)} (h : EvenOn C univ)
    {i j : Fin n} (hij : i ≠ j) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hp : two i j a b ∈ C) (x : Vec n) (hx : x ∈ C) :
    x j = x i / a * b := by
  have hk (v : Vec n) (hv : v ∈ C) (hvi : v i = 0) : v j = 0 := by
    have hsub := eraseSupport h hp v hv
    rw [sum_filter] at hsub
    have H := congrArg (fun t : Bit => t - ∑ k, if two i j a b k = 0 then wt (v k) else 0)
      (h v hv)
    rw [← sum_sub_distrib, sum_pair _ hij (by
      intro k hi hj
      simp [two_other hi hj]), hsub] at H
    by_contra hvj
    simp [two_snd hij, ha, hb, hvi, wt_zero, wt_ne hvj] at H
  have hv := hk (x - (x i / a) • two i j a b)
    (C.sub_mem hx (C.smul_mem _ hp)) (by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, two_fst, div_mul_cancel₀ _ ha, sub_self])
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, two_snd hij, sub_eq_zero] using hv
end Knot846
