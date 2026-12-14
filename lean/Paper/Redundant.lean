module
import all Init.Data.Array.Basic
public import Paper.Assembly
@[expose] public section
/-! Prove redundancy for this particular diagram inside an arbitrary group.
This means the topological Wirtinger input need only supply all crossings. -/
namespace Paper
open Knot846
variable {H : Type} [Group H]
theorem exchange {u x y : H} (h : u * x = y * u) : y⁻¹ * u = u * x⁻¹ := by
  calc
    y⁻¹ * u = y⁻¹ * (u*x) * x⁻¹ := by group
    _ = u * x⁻¹ := by rw [h]; group

theorem last_rel (a : ℕ → H) (h : ∀ k, k < 11 → Satisfies a (cross k)) :
    Satisfies a (cross 11) := by
  have h0 : a 3 * a 1 = a 0 * a 3 := by
    have hh := h 0 (by decide)
    rw [show cross 0 = (3, 1, 0) by decide +kernel] at hh
    exact hh
  have h1 : a 2 * a 7 = a 6 * a 2 := by
    have hh := h 1 (by decide)
    rw [show cross 1 = (2, 7, 6) by decide +kernel] at hh
    exact hh
  have h2 : a 3 * a 7 = a 8 * a 3 := by
    have hh := h 2 (by decide)
    rw [show cross 2 = (3, 7, 8) by decide +kernel] at hh
    exact hh
  have h3 : a 9 * a 3 = a 4 * a 9 := by
    have hh := h 3 (by decide)
    rw [show cross 3 = (9, 3, 4) by decide +kernel] at hh
    exact hh
  have h4 : a 5 * a 0 = a 11 * a 5 := by
    have hh := h 4 (by decide)
    rw [show cross 4 = (5, 0, 11) by decide +kernel] at hh
    exact hh
  have h5 : a 6 * a 11 = a 10 * a 6 := by
    have hh := h 5 (by decide)
    rw [show cross 5 = (6, 11, 10) by decide +kernel] at hh
    exact hh
  have h6 : a 7 * a 9 = a 10 * a 7 := by
    have hh := h 6 (by decide)
    rw [show cross 6 = (7, 9, 10) by decide +kernel] at hh
    exact hh
  have h7 : a 0 * a 8 = a 9 * a 0 := by
    have hh := h 7 (by decide)
    rw [show cross 7 = (0, 8, 9) by decide +kernel] at hh
    exact hh
  have h8 : a 9 * a 1 = a 2 * a 9 := by
    have hh := h 8 (by decide)
    rw [show cross 8 = (9, 1, 2) by decide +kernel] at hh
    exact hh
  have h9 : a 10 * a 3 = a 2 * a 10 := by
    have hh := h 9 (by decide)
    rw [show cross 9 = (10, 3, 2) by decide +kernel] at hh
    exact hh
  have h10 : a 11 * a 6 = a 5 * a 11 := by
    have hh := h 10 (by decide)
    rw [show cross 10 = (11, 6, 5) by decide +kernel] at hh
    exact hh
  have mid : a 10 * a 3 * a 7 = a 6 * a 9 * a 1 := by
    rw [h9,mul_assoc,← h6,← mul_assoc,h1,mul_assoc,← h8,← mul_assoc]
  have e4 : a 4 = a 9 * a 3 * (a 9)⁻¹ := by rw [h3]; group
  have e9 : a 9 = a 0 * a 8 * (a 0)⁻¹ := by rw [h7]; group
  have eq : a 4 * (a 6)⁻¹ * a 10 = a 0 := by
    calc
      _ = a 9 * a 3 * (a 9)⁻¹ * (a 6)⁻¹ * a 10 := by rw [e4]
      _ = a 0 * a 8 * ((a 0)⁻¹ * a 3) * (a 9)⁻¹ * (a 6)⁻¹ * a 10 := by
        conv_lhs => lhs; lhs; lhs; lhs; rw [e9]
        group
      _ = a 0 * (a 8 * a 3) * (a 1)⁻¹ * (a 9)⁻¹ * (a 6)⁻¹ * a 10 := by
        rw [exchange h0]; group
      _ = a 0 * ((a 10)⁻¹ * (a 10 * a 3 * a 7)) * (a 1)⁻¹ * (a 9)⁻¹ * (a 6)⁻¹ * a 10 := by
        rw [← h2]; group
      _ = a 0 := by rw [mid]; group
  have t4 : a 0 * (a 5)⁻¹ = (a 5)⁻¹ * a 11 := by
    calc
      _ = (a 5)⁻¹ * (a 5 * a 0) * (a 5)⁻¹ := by group
      _ = _ := by rw [h4]; group
  have t5 : a 11 * (a 6)⁻¹ = (a 6)⁻¹ * a 10 := by
    calc
      _ = (a 6)⁻¹ * (a 6 * a 11) * (a 6)⁻¹ := by group
      _ = _ := by rw [h5]; group
  rw [show cross 11 = (0,5,4) by decide +kernel]
  change a 0 * a 5 = a 4 * a 0
  have ex : a 4 * a 0 * (a 5)⁻¹ = a 0 := by
    rw [mul_assoc,t4,exchange h10,t5,← mul_assoc,eq]
  exact (eq_mul_inv_iff_mul_eq.mp ex.symm)

/-- All crossings and d+1 arcs are included in this interface. -/
structure FullWirtinger (P : Exterior) (c : ℕ → Triple) (d : ℕ) where
  a : ℕ → P.G
  last : ∀ i, d ≤ i → a i = P.m
  length : ∀ i, P.len (a i) = 1
  rel : ∀ k, k ≤ d → Satisfies a (c k)
  induction : ∀ C : P.G → Prop, C 1 → C P.m → (∀ i, C (a i)) →
    (∀ x y, C x → C y → C (x*y)) → (∀ x, C x → C x⁻¹) → ∀ x, C x
  extend : ∀ (H : Type) [Group H] (m : H) (b : ℕ → H),
    (∀ i, d ≤ i → b i = m) → (∀ k, k ≤ d → Satisfies b (c k)) →
    ∃ f : P.G →* H, f P.m = m ∧ ∀ i, f (a i) = b i

def drop_last {P : Exterior} (W : FullWirtinger P cross 11) : Wirtinger P cross 11 where
  a := W.a
  last := W.last
  length := W.length
  rel k hk := W.rel k hk.le
  induction := W.induction
  extend H _ m b hl hr := W.extend H m b hl (by
    intro k hk
    rcases hk.eq_or_lt with rfl | h
    · exact last_rel b hr
    exact hr k h)
end Paper
