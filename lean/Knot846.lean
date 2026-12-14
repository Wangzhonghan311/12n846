module

public import Knot846.Complex
public import Knot846.Nonvacuous

@[expose] public section

/-!
Main exports. This is an algebraic obstruction for the specific combinatorial
presentation, not a formalization of the geometric slice-disk theorem.
-/
namespace Knot846

/-- The simultaneous norm condition on all characters trivial on a single
invariant metabolizer. Allow even a zero determinant to escape the test. -/
def HasNormData (n : ℕ) : Prop :=
  ∃ B : Linking, GoodForm B ∧
    ∃ M : AddSubgroup (GroupN n), Stable M ∧ Metabolic B M ∧
    ∀ χ : Character n, (∀ x ∈ M, χ x = 0) →
      (deletedFox χ).det ≠ 0 → NormAway (deletedFox χ).det

/-- All logic down to the arithmetic assertions, including correctness
of the executable determinant algorithm. Does not use native_decide. -/
theorem obstruction_if_checked (ha : Arithmetic) {n : ℕ} (hn : 0 < n)
    (B : Linking) (hb : GoodForm B) (M : AddSubgroup (GroupN n))
    (hs : Stable M) (hm : Metabolic B M) :
    ∃ χ : Character n, (∀ x ∈ M, χ x = 0) ∧
      (∀ r i, ((wordPair r i).1.map (weight χ)).prod =
        ((wordPair r i).2.map (weight χ)).prod) ∧
      (deletedFox χ).det ≠ 0 ∧ ¬NormAway (deletedFox χ).det := by
  obtain ⟨χ,hχ,hne,hbad⟩ := presentation_of_arithmetic ha hn B hb M hs hm
  refine ⟨χ,hχ,words_agree χ,?_⟩
  rw [deleted_det]
  exact ⟨hne,hbad⟩

/-- The full concrete, unbounded algebraic result. -/
theorem obstruction {n : ℕ} (hn : 0 < n)
    (B : Linking) (hb : GoodForm B) (M : AddSubgroup (GroupN n))
    (hs : Stable M) (hm : Metabolic B M) :
    ∃ χ : Character n, (∀ x ∈ M, χ x = 0) ∧
      (deletedFox χ).det ≠ 0 ∧ ¬NormAway (deletedFox χ).det := by
  obtain ⟨χ,hχ,_,hne,hbad⟩ := obstruction_if_checked arithmetic_checked hn B hb M hs hm
  exact ⟨χ,hχ,hne,hbad⟩

/-- The displayed diagram fails the simultaneous norm condition for every
positive number of copies, regardless of the choice of linking pairing. -/
theorem no_norm_data (n : ℕ) (hn : 0 < n) : ¬ HasNormData n := by
  rintro ⟨B,hb,M,hs,hm,hall⟩
  obtain ⟨χ,ha,hne,hbad⟩ := obstruction hn B hb M hs hm
  exact hbad (hall χ ha hne)

/-- An order is the determinant of any finite square presentation of the
localized first homology, up to an arbitrary unit of the localized ring. -/
inductive IsOrder {n : ℕ} (χ : Character n) (p : Loc) : Prop where
  | ofPresentation {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I Loc)
      (e : FoxH1 χ ≃ₗ[Loc] Coker A) (h : Associated A.det p) : IsOrder χ p

theorem order_iff {n : ℕ} (χ : Character n) (p : Loc) :
    IsOrder χ p ↔ Associated (toLoc (deletedFox χ).det) p := by
  constructor
  · rintro ⟨A,e,h⟩
    exact (order_formula χ e).symm.trans h
  · intro h
    refine .ofPresentation (localFox χ) (fox_presentation χ) ?_
    rw [RingHom.map_det] at h
    exact h

open Polynomial in
theorem norm_to_local {f : E[X]} (h : NormAway f) : LocalNorm (toLoc f) := by
  obtain ⟨a,b,c,d,u,g,hu,he⟩ := h
  have hx : IsUnit (toLoc X) := IsLocalization.Away.isUnit_of_dvd denom (dvd_mul_right _ _)
  have hp : IsUnit (toLoc (X^a * (X-1)^b)) := by
    rw [map_mul,map_pow,map_pow]
    exact (hx.pow a).mul (step_unit.pow b)
  have hq : IsUnit (toLoc (C u * X^c * (X-1)^d)) := by
    rw [map_mul,map_mul,map_pow,map_pow]
    exact (((isUnit_iff_ne_zero.mpr hu).map C |>.map toLoc).mul (hx.pow c)).mul (step_unit.pow d)
  refine ⟨g,(associated_unit_mul_right _ _ hq).trans ?_⟩
  rw [← map_mul,← he,map_mul]
  exact associated_unit_mul_left _ _ hp

theorem norm_order_iff {n : ℕ} (χ : Character n) :
    (∃ p, IsOrder χ p ∧ LocalNorm p) ↔ NormAway (deletedFox χ).det := by
  constructor
  · rintro ⟨p,hp,h,hh⟩
    exact local_to_norm ⟨h,hh.trans ((order_iff χ p).mp hp).symm⟩
  · intro h
    exact ⟨_,(order_iff χ _).mpr (Associated.refl _),norm_to_local h⟩

/-- This condition only refers to the two full boundaries through FoxH1.
It does not prescribe a minor, basis, number of generators or unit factor. -/
def HasOrderData (n : ℕ) : Prop :=
  ∃ B : Linking, GoodForm B ∧
    ∃ M : AddSubgroup (GroupN n), Stable M ∧ Metabolic B M ∧
    ∀ χ : Character n, (∀ x ∈ M, χ x = 0) → ∃ p, IsOrder χ p ∧ LocalNorm p

theorem order_data_iff (n : ℕ) : HasOrderData n ↔ HasNormData n := by
  constructor
  · rintro ⟨B,hb,M,hs,hm,h⟩
    exact ⟨B,hb,M,hs,hm,fun χ hχ _ => (norm_order_iff χ).mp (h χ hχ)⟩
  · rintro ⟨B,hb,M,hs,hm,h⟩
    refine ⟨B,hb,M,hs,hm,fun χ hχ => (norm_order_iff χ).mpr ?_⟩
    by_cases hz : (deletedFox χ).det = 0
    · refine ⟨0,0,0,0,1,0,one_ne_zero,?_⟩
      simp [hz]
    exact h χ hχ hz

/-- The obstruction produces a nonzero order, and rules out the norm
condition for every representative of it. Only standard axioms are used
with the finite arithmetic statement made explicit. -/
theorem bad_order_of_arithmetic (ha : Arithmetic) {n : ℕ} (hn : 0 < n)
    (B : Linking) (hb : GoodForm B) (M : AddSubgroup (GroupN n))
    (hs : Stable M) (hm : Metabolic B M) :
    ∃ χ : Character n, (∀ x ∈ M, χ x = 0) ∧
      (∃ p, IsOrder χ p ∧ p ≠ 0) ∧ (∀ p, IsOrder χ p → ¬ LocalNorm p) := by
  obtain ⟨χ,hχ,_,hnz,hbad⟩ := obstruction_if_checked ha hn B hb M hs hm
  refine ⟨χ,hχ,⟨_,(order_iff χ _).mpr (Associated.refl _),?_⟩,?_⟩
  · exact fun h => hnz (inj_toLoc (h.trans (map_zero toLoc).symm))
  · exact fun p hp h => hbad ((norm_order_iff χ).mp ⟨p,hp,h⟩)

theorem no_order_data (n : ℕ) (hn : 0 < n) : ¬ HasOrderData n := by
  rintro ⟨B,hb,M,hs,hm,h⟩
  obtain ⟨χ,hχ,_,hbad⟩ := bad_order_of_arithmetic arithmetic_checked hn B hb M hs hm
  obtain ⟨p,hp,hN⟩ := h χ hχ
  exact hbad p hp hN

end Knot846
