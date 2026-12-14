module

public import Knot846.Parity

@[expose] public section

/-! The dual linking form in the two reciprocal eigencoordinates. -/
namespace Knot846
open Finset
variable {n : ℕ}

def deck (z : Space n) : Space n := ((210 : F) • z.1, (464 : F) • z.2)
def link (z w : Space n) : F := ∑ i, (z.1 i * w.2 i + z.2 i * w.1 i)

def Invariant (L : Submodule F (Space n)) : Prop := ∀ z ∈ L, deck z ∈ L
def SelfDual (L : Submodule F (Space n)) : Prop :=
  ∀ z, z ∈ L ↔ ∀ w ∈ L, link z w = 0

def leftCode (L : Submodule F (Space n)) : Submodule F (Vec n) where
  carrier := {x | (x,0) ∈ L}
  zero_mem' := L.zero_mem
  add_mem' {x y} hx hy := by
    change (x,0) ∈ L at hx
    change (y,0) ∈ L at hy
    change (x+y,0) ∈ L
    simpa only [Prod.mk_add_mk, add_zero] using L.add_mem hx hy
  smul_mem' c x hx := by
    change (x,0) ∈ L at hx
    change (c • x,0) ∈ L
    have H := L.smul_mem c hx
    change (c • x,c • (0 : Vec n)) ∈ L at H
    rwa [smul_zero] at H

def rightCode (L : Submodule F (Space n)) : Submodule F (Vec n) where
  carrier := {y | (0,y) ∈ L}
  zero_mem' := L.zero_mem
  add_mem' {x y} hx hy := by
    change (0,x) ∈ L at hx
    change (0,y) ∈ L at hy
    change (0,x+y) ∈ L
    simpa only [Prod.mk_add_mk, add_zero] using L.add_mem hx hy
  smul_mem' c y hy := by
    change (0,y) ∈ L at hy
    change (0,c • y) ∈ L
    have H := L.smul_mem c hy
    change (c • (0 : Vec n),c • y) ∈ L at H
    rwa [smul_zero] at H

theorem split_axes {L : Submodule F (Space n)} (hinv : Invariant L)
    {z : Space n} (hz : z ∈ L) : z.1 ∈ leftCode L ∧ z.2 ∈ rightCode L := by
  have hc : (210: F) - 464 ≠ 0 := by decide
  have hv := L.smul_mem ((210 : F) - 464)⁻¹ (L.sub_mem (hinv _ hz) (L.smul_mem (464 : F) hz))
  have he : ((210 : F) - 464)⁻¹ • (deck z - (464 : F) • z) = (z.1,0) := by
    apply Prod.ext
    · change ((210 : F) - 464)⁻¹ • ((210 : F) • z.1 - (464 : F) • z.1) = z.1
      rw [← sub_smul, inv_smul_smul₀ hc]
    · change ((210 : F) - 464)⁻¹ • ((464 : F) • z.2 - (464 : F) • z.2) = 0
      rw [sub_self,smul_zero]
  rw [he] at hv
  refine ⟨hv,?_⟩
  have hs := L.sub_mem hz hv
  change (z.1 - z.1, z.2 - (0 : Vec n)) ∈ L at hs
  rwa [sub_self,sub_zero] at hs

def zeros (x : Vec n) : Bit := ∑ i, (1 - wt (x i))

/-- The witness can be on either axis, or use one mixed pair. -/
def TestWord (z : Space n) : Prop :=
  (z.2 = 0 ∧ zeros z.1 ≠ 0) ∨
  (z.1 = 0 ∧ zeros z.2 ≠ 0) ∨
  ∃ i j : Fin n, i ≠ j ∧ ∃ d : F, d ≠ 0 ∧
    z = (two i j 1 d, two i j 3 (-3 / d))

theorem evenOfZeros {C : Submodule F (Vec n)} (h : ∀ x ∈ C, zeros x = 0) :
    EvenOn C univ := by
  intro x hx
  have h0 := h 0 C.zero_mem
  simp only [zeros, Pi.zero_apply, wt_zero, sub_zero] at h0
  have hv := h x hx
  rw [zeros, sum_sub_distrib, h0, zero_sub, neg_eq_zero] at hv
  exact hv

theorem find_word (hn : 0 < n) (L : Submodule F (Space n)) (hinv : Invariant L)
    (hsd : SelfDual L) : ∃ z ∈ L, TestWord z := by
  by_cases hA : ∀ x ∈ leftCode L, zeros x = 0
  case neg =>
    push Not at hA
    obtain ⟨x,hx,h⟩ := hA
    exact ⟨(x,0),hx,Or.inl ⟨rfl,h⟩⟩
  by_cases hB : ∀ x ∈ rightCode L, zeros x = 0
  case neg =>
    push Not at hB
    obtain ⟨y,hy,h⟩ := hB
    exact ⟨(0,y),hy,Or.inr (Or.inl ⟨rfl,h⟩)⟩
  have hL := evenOfZeros hA
  have hR := evenOfZeros hB
  let i : Fin n := ⟨0,hn⟩
  have hx : ∃ x ∈ leftCode L, x i ≠ 0 := by
    by_contra! hmiss
    let e : Vec n := fun k => if k = i then 1 else 0
    have hy : e ∈ rightCode L := by
      apply (hsd (0,e)).mpr
      intro z hz
      have hzi := hmiss _ (split_axes hinv hz).1
      simp [link,e,ite_mul,hzi]
    have he := hR e hy
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hki => by simp [e,hki,wt_zero])] at he
    simp [e,wt] at he
  obtain ⟨x,hx,hxi⟩ := hx
  obtain ⟨j,hij,d,hd,hrel⟩ := proportional hL i hx hxi
  have h3 : (3 : F) ≠ 0 := by decide
  have hp : two i j 3 (-3 / d) ∈ rightCode L := by
    apply (hsd (0,two i j 3 (-3 / d))).mpr
    intro z hz
    simp only [link,Pi.zero_apply,zero_mul,zero_add]
    rw [sum_pair _ hij (fun k hki hkj => by simp [two_other hki hkj]),
      two_fst,two_snd hij,hrel _ (split_axes hinv hz).1]
    field_simp
    ring
  refine ⟨(two i j 1 d,two i j 3 (-3 / d)),?_,
    Or.inr (Or.inr ⟨i,j,hij,d,hd,rfl⟩)⟩
  apply (hsd _).mpr
  intro z hz
  obtain ⟨hzL,hzR⟩ := split_axes hinv hz
  have hrat := pair_ratio hR hij h3 (div_ne_zero (neg_ne_zero.mpr h3) hd) hp _ hzR
  simp only [link]
  rw [sum_pair _ hij (fun k hki hkj => by simp [two_other hki hkj]),
    two_fst,two_fst,two_snd hij,two_snd hij,hrel _ hzL,hrat]
  field_simp
  ring

end Knot846
