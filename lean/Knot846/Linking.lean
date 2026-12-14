module

public import Knot846.Diagram
public import Mathlib.LinearAlgebra.BilinearForm.Basic

@[expose] public section

/-! Pass from a metabolizer on homology to the whole annihilator in
character coordinates. The linking form is not hard-coded. -/
namespace Knot846
open Finset

abbrev Form := LinearMap.BilinForm F (F × F)

def Preserved (B : Form) : Prop := ∀ x y, B (eigenStep x) (eigenStep y) = B x y

theorem off_diagonal (B : Form) (hs : B.IsSymm) (hn : B.Nondegenerate) (hp : Preserved B) :
    ∃ c : F, c ≠ 0 ∧ ∀ x y, B x y = c * (x.1*y.2 + x.2*y.1) := by
  let u : F × F := (1,0)
  let v : F × F := (0,1)
  have hd (w : F × F) (a : F) (ha : a*a - 1 ≠ 0) (hw : eigenStep w = a • w) :
      B w w = 0 := by
    have he := hp w w
    rw [hw, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at he
    exact (mul_eq_zero.mp (show (a*a-1) * B w w = 0 by
      rw [sub_mul,one_mul,he,sub_self])).resolve_left ha
  have hu : B u u = 0 := hd u 210 (by decide) (by simp [eigenStep,u,Prod.smul_mk])
  have hv : B v v = 0 := hd v 464 (by decide) (by simp [eigenStep,v,Prod.smul_mk])
  let c := B u v
  have ex (x : F × F) : x = x.1 • u + x.2 • v := by
    simp [u,v,Prod.smul_mk]
  have he (x y : F × F) : B x y = c * (x.1*y.2 + x.2*y.1) := by
    conv_lhs => rw [ex x,ex y]
    simp only [map_add,LinearMap.add_apply,LinearMap.smul_apply,map_smul,smul_eq_mul,hu,hv,
      hs.eq v u]
    dsimp only [c]
    ring
  refine ⟨c,?_,he⟩
  intro h
  have hz := hn.1 u (fun y => by rw [he,h,zero_mul])
  exact one_ne_zero (congrArg Prod.fst hz : (1:F) = 0)

variable {n : ℕ}

/-- Orthogonal sum of n identical marked forms, before passing to characters. -/
def IsMetabolizer (B : Form) (M : Submodule F (Space n)) : Prop :=
  ∀ x, x ∈ M ↔ ∀ y ∈ M, ∑ i, B (x.1 i,x.2 i) (y.1 i,y.2 i) = 0

/-- Evaluation of an additive character on a homology class. -/
def pairing (z x : Space n) : F := ∑ i, (z.1 i * x.1 i + z.2 i * x.2 i)

def ann (M : Submodule F (Space n)) : Submodule F (Space n) where
  carrier := {z | ∀ x ∈ M, pairing z x = 0}
  zero_mem' := by intro x _; simp [pairing]
  add_mem' {z w} hz hw := by
    intro x hx
    have h : pairing (z+w) x = pairing z x + pairing w x := by
      simp only [pairing,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
      ring
    rw [h,hz x hx, hw x hx,add_zero]
  smul_mem' c z hz := by
    intro x hx
    have h : pairing (c • z) x = c * pairing z x := by
      simp [pairing,mul_sum,mul_add,mul_assoc]
    rw [h,hz x hx,mul_zero]

theorem ann_invariant (M : Submodule F (Space n)) (h : Invariant M) : Invariant (ann M) := by
  intro z hz x hx
  have he : pairing (deck z) x = pairing z (deck x) := by
    unfold pairing
    apply sum_congr rfl
    intro i _
    simp only [deck,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact hz _ (h _ hx)

theorem ann_dual (M : Submodule F (Space n)) (hd : SelfDual M) : SelfDual (ann M) := by
  have sw (z : Space n) : z ∈ ann M ↔ z.swap ∈ M := by
    rw [hd]
    change (∀ x ∈ M, pairing z x = 0) ↔ _
    have h (x : Space n) : link z.swap x = pairing z x := by
      simp only [link,pairing,Prod.fst_swap,Prod.snd_swap,add_comm]
    simp only [h]
  have he (z w : Space n) : link z.swap w.swap = link z w := by
    simp only [link,Prod.fst_swap,Prod.snd_swap,add_comm]
  intro z
  rw [sw,hd]
  constructor
  · intro h w hw
    rw [← he]
    exact h _ ((sw w).mp hw)
  · intro h w hw
    have ht := h w.swap ((sw w.swap).mpr (by simpa only [Prod.swap_swap]))
    simpa only [Prod.swap_swap] using (he z w.swap).trans ht

theorem dual_of_metabolizer (B : Form) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (hp : Preserved B) (M : Submodule F (Space n)) (hm : IsMetabolizer B M) :
    SelfDual M := by
  obtain ⟨c,hc,he⟩ := off_diagonal B hs hn hp
  intro x
  rw [hm x]
  simp only [he,← Finset.mul_sum,mul_eq_zero,hc,false_or,link]

/-- Obstruction before the passage to character coordinates. -/
theorem metabolizer_obstruction_of_arithmetic (ha : Arithmetic) (hn : 0 < n)
    (B : Form) (hs : B.IsSymm) (hnd : B.Nondegenerate) (hp : Preserved B)
    (M : Submodule F (Space n)) (hi : Invariant M) (hm : IsMetabolizer B M) :
    ∃ z : Space n, (∀ x ∈ M, pairing z x = 0) ∧ productPoly ξ z ≠ 0 ∧
      ¬NormAway (productPoly ξ z) :=
  exact_of_arithmetic ha hn (ann M) (ann_invariant M hi)
    (ann_dual M (dual_of_metabolizer B hs hnd hp M hm))

end Knot846
