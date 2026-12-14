module

public import Knot846.Witness
public import Knot846.Multiplicity
public import Knot846.Norm

@[expose] public section

/-! Connect the two concrete characters and all 700 partners to the
arbitrary-dimensional obstruction. The hypothesis Arithmetic is discharged
separately in the top-level file, so the logic can be audited independently. -/
namespace Knot846
open Polynomial Finset

variable {n : ℕ}

noncomputable def determinantProduct (z : Space n) : K[X] :=
  ∏ i, D (z.1 i) (z.2 i)

theorem prod_order {ι : Type} (s : Finset ι) (p : ι → K[X]) (t : K)
    (hn : ∀ i ∈ s, p i ≠ 0) :
    (rootMultiplicity t (∏ i ∈ s, p i) : Bit) =
      ∑ i ∈ s, (rootMultiplicity t (p i) : Bit) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootMultiplicity_eq_zero (show ¬(1 : K[X]).IsRoot t by simp [IsRoot.def])]
  | @insert i s hi ih =>
    have hrest : ∀ j ∈ s, p j ≠ 0 := fun j hj => hn j (mem_insert_of_mem hj)
    have hp := mul_ne_zero (hn i (mem_insert_self _ _)) (prod_ne_zero_iff.mpr hrest)
    rw [prod_insert hi,sum_insert hi,rootMultiplicity_mul hp,Nat.cast_add,ih hrest]

def Bad (p : K[X]) : Prop := p ≠ 0 ∧ ¬NormAway p

theorem bad_of_order (t : K) (ht : t ≠ 0 ∧ t ≠ 1 ∧ star t * t = 1)
    (z : Space n) (w : Fin n → Bit) (hs : ∑ i, w i ≠ 0)
    (hh : ∀ i, D (z.1 i) (z.2 i) ≠ 0 ∧
      (rootMultiplicity t (D (z.1 i) (z.2 i)) : Bit) = w i) :
    Bad (determinantProduct z) := by
  have hn := fun i (_ : i ∈ (univ : Finset (Fin n))) => (hh i).1
  have hne : determinantProduct z ≠ 0 := prod_ne_zero_iff.mpr hn
  refine ⟨hne,fun hN => hs ?_⟩
  have he := norm_even ht.1 ht.2.1 ht.2.2 hne hN
  rw [determinantProduct,prod_order _ _ _ hn] at he
  exact (sum_congr rfl fun i _ => (hh i).2.symm).trans he

theorem bad_axis (h : Arithmetic) (z : Space n) (x : Vec n)
    (hx : zeros x ≠ 0) (hz : z = (x,0) ∨ z = (0,x)) :
    Bad (determinantProduct z) := by
  obtain ⟨h0,_,_,hreg⟩ := h
  obtain ⟨_,_,_,_,ht,ht',hs,_⟩ := units
  refine bad_of_order t0 ⟨ht,ht',hs⟩ z (fun i => 1 - wt (x i)) hx ?_
  intro i
  by_cases hi : x i = 0
  · have hp := simple_sound h0
    rcases hz with rfl | rfl <;>
      simpa only [Pi.zero_apply,hi,wt_zero,sub_zero,hp.2,Nat.cast_one,and_true] using hp.1
  · obtain ⟨ha,hb,_⟩ := hreg _ hi
    rcases hz with rfl | rfl
    · obtain ⟨hne,hm⟩ := regular_sound ha
      simp only [Pi.zero_apply,hm,Nat.cast_zero,wt_ne hi, sub_self, hne,ne_eq,
        not_false_eq_true,and_self]
    · obtain ⟨hne,hm⟩ := regular_sound hb
      simp only [Pi.zero_apply,hm,Nat.cast_zero,wt_ne hi, sub_self, hne,ne_eq,
        not_false_eq_true,and_self]

theorem bad_pair (h : Arithmetic) {i j : Fin n} (hij : i ≠ j) {d : F} (hd : d ≠ 0) :
    Bad (determinantProduct (two i j 1 d,two i j 3 (-3 / d))) := by
  obtain ⟨_,h1,h00,hreg⟩ := h
  obtain ⟨_,_,_,_,_,_,_,ht⟩ := units
  refine bad_of_order t1 ht _ (fun k => if k = i then 1 else 0) (by simp) ?_
  intro k
  by_cases hi : k = i
  · subst k
    obtain ⟨hne,hm⟩ := simple_sound h1
    simpa only [two_fst,ite_true,hm,Nat.cast_one,and_true] using hne
  by_cases hj : k = j
  · subst k
    obtain ⟨hne,hm⟩ := regular_sound (hreg d hd).2.2
    simpa only [two_snd hij,ite_eq_right hi,hm,Nat.cast_zero,and_true] using hne
  · obtain ⟨hne,hm⟩ := regular_sound h00
    simpa only [two_other hi hj,ite_eq_right hi,hm,Nat.cast_zero,and_true] using hne

theorem test_bad (h : Arithmetic) (z : Space n) (hw : TestWord z) :
    Bad (determinantProduct z) := by
  rcases hw with ⟨hy,hx⟩ | ⟨hx,hy⟩ | ⟨i,j,hij,d,hd,rfl⟩
  · exact bad_axis h z z.1 hx (Or.inl (Prod.ext rfl hy))
  · exact bad_axis h z z.2 hy (Or.inr (Prod.ext hx rfl))
  · exact bad_pair h hij hd

theorem obstruction_of_arithmetic (h : Arithmetic) (hn : 0 < n)
    (L : Submodule F (Space n)) (hi : Invariant L) (hl : SelfDual L) :
    ∃ z ∈ L, determinantProduct z ≠ 0 ∧ ¬NormAway (determinantProduct z) := by
  obtain ⟨z,hz,hw⟩ := find_word hn L hi hl
  exact ⟨z,hz,test_bad h z hw⟩
end Knot846
