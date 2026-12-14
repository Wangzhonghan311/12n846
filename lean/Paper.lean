module

public import Paper.Census

@[expose] public section
/-!
Conditional paper theorem for the supplied PD code of 12n_846. The objects and
laws of geometry are explicit *arguments*. In particular this file neither
postulates a knot-specific slice obstruction nor declares a new axiom.
-/
namespace Paper
open Knot846
noncomputable section
variable {U V : Data} {n : ℕ}

theorem norm_for_character (A : Base V.ext n) (η : V.fill.H →+ F)
    (p : L) (ho : AlexanderOrder V η p) (hn : p = 0 ∨ KLNorm (correction V η) p) :
    LocalNorm (toLoc (deletedFox (pull A η)).det) := by
  obtain ⟨b,T,e,ha⟩ := ho
  have hn' : LocalNorm (φ p) := by
    rcases hn with rfl | h
    · refine ⟨0,?_⟩
      rw [zero_mul,map_zero,map_zero]
    exact reduce_KL h
  obtain ⟨g,hg⟩ := hn'
  exact ⟨g,(hg.trans (ha.map φ).symm).trans (bar_to_fox A η b T e)⟩

/-- The only passage from the external norm condition to the obstruction.
One metabolizer is chosen first, then every character annihilating it is tested. -/
theorem order_data_of_KL (W : Wirtinger U.ext cross 11) (J : Gluing U V n)
    (hn : 0 < n) (h : KLCondition V) : HasOrderData n := by
  obtain ⟨N,hN,hnorm⟩ := h
  obtain ⟨B,hB,hs,hm⟩ := J.transfer W ⟨0,hn⟩ N hN
  refine ⟨B,hB,_,hs,hm,?_⟩
  intro χ hχ
  let η := χ.comp (J.e W).symm.toAddMonoidHom
  have hη (x : V.fill.H) (hx : x ∈ N) : η x = 0 := by
    apply hχ
    change J.e W ((J.e W).symm x) ∈ N
    rwa [AddEquiv.apply_symm_apply]
  obtain ⟨p,hp,he⟩ := hnorm η hη
  have ht : pull (J.base W) η = χ := by
    apply AddMonoidHom.ext
    intro x
    change χ ((J.e W).symm (J.e W x)) = χ x
    rw [AddEquiv.symm_apply_apply]
  have hg := norm_for_character (J.base W) η p hp he
  rw [ht] at hg
  exact ⟨_,(order_iff χ _).mpr (Associated.refl _),hg⟩

/-- Purely algebraic exclusion. No slice theory or concordance laws
are hypotheses. The inputs refer only to a base presentation and gluing. -/
theorem no_KL (W : Wirtinger U.ext cross 11) (J : Gluing U V n) (hn : 0 < n) :
    ¬ KLCondition V :=
  fun h => no_order_data n hn (order_data_of_KL W J hn h)

theorem exclude_if_checked (ha : Arithmetic) (W : Wirtinger U.ext cross 11)
    (J : Gluing U V n) (hn : 0 < n) : ¬ KLCondition V := by
  intro h
  obtain ⟨B,hB,M,hs,hm,hall⟩ := order_data_of_KL W J hn h
  obtain ⟨χ,hχ,_,hbad⟩ := bad_order_of_arithmetic ha hn B hB M hs hm
  obtain ⟨p,hp,hN⟩ := hall χ hχ
  exact hbad p hp hN

/-- Pointwise geometric form. Given the ordinary marked-group and gluing
facts, a proper locally flat disk contradicts the external obstruction.
Neither concordance classes nor the abstract indexing of knots are needed. -/
theorem no_disk (K S : Geometric) (W : FullWirtinger K.mark.exterior cross 11)
    (J : Gluing K.data S.data n) (hn : 0 < n)
    (kl : BoundsDisk S.knot → KLCondition S.data) :
    ¬ ∃ d : Disk → Ball, ProperFlat d ∧ ∀ u : S1, d u.val = S.knot.path u :=
  fun hd => no_KL (drop_last W) J hn (kl hd)

variable {T : World}

theorem pass_to_orders (hc : ConcordanceLaws T) (K : T.Knot)
    (h : ∀ n : ℕ, 0 < n → ¬ T.slice (T.copies K n)) :
    addOrderOf (T.top K) = 0 ∧ addOrderOf (T.smooth K) = 0 := by
  have htop (n : ℕ) (hn : 0 < n) : n • T.top K ≠ 0 :=
    fun e => h n hn (hc.zero _ ((hc.add K n hn).trans e))
  refine ⟨addOrderOf_eq_zero_iff'.mpr htop,addOrderOf_eq_zero_iff'.mpr ?_⟩
  intro n hn he
  have hh := congrArg T.forget he
  rw [map_nsmul,hc.forget,map_zero] at hh
  exact htop n hn hh

def Claim (T : World) (K : T.Knot) : Prop :=
  (∀ n : ℕ, 0 < n → ¬ T.slice (T.copies K n)) ∧
  addOrderOf (T.top K) = 0 ∧ addOrderOf (T.smooth K) = 0

/-- All deductive steps with the finite computation isolated as an argument. -/
theorem infinite_order_if_checked (ha : Arithmetic) (T : World)
    (wir : DiagramTheorem T) (sum : SumTheorem T) (kl : KirkLivingston T)
    (hc : ConcordanceLaws T) (K : T.Knot) (hd : T.diagram K pd) : Claim T K := by
  have hw := wir K pd hd pd_input.1
  rw [extract_pd,pd_input.2] at hw
  obtain ⟨W⟩ := hw
  have h (n : ℕ) (hn : 0 < n) : ¬ T.slice (T.copies K n) := by
    obtain ⟨J⟩ := sum K n hn
    exact fun s => exclude_if_checked ha (drop_last W) J hn (kl _ s)
  exact ⟨h,pass_to_orders hc K h⟩

/-- The paper-level statement. The conclusion spells out both infinite
orders using Mathlib's convention and also rules out each positive slice multiple. -/
theorem infinite_order (T : World)
    (wir : DiagramTheorem T) (sum : SumTheorem T) (kl : KirkLivingston T)
    (hc : ConcordanceLaws T) (K : T.Knot) (hd : T.diagram K pd) :
    (∀ n : ℕ, 0 < n → ¬ BoundsDisk (T.geom (T.copies K n)).knot) ∧
    addOrderOf (T.top K) = 0 ∧ addOrderOf (T.smooth K) = 0 :=
  infinite_order_if_checked arithmetic_checked T wir sum kl hc K hd
end
end Paper
