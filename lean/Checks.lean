import Paper
open Knot846 Polynomial

/-! Boundary and negative tests. These declarations are never imported
into the proof. The ordinary guard checks run only in this separate file. -/
theorem empty_case : HasNormData 0 := by
  obtain ⟨B,hB,M,hM,hm⟩ := not_vacuous 0
  refine ⟨B,hB,M,hM,hm,?_⟩
  intro χ _ _
  rw [deleted_det]
  have h : twistProduct χ = 1 := by simp [twistProduct]
  rw [h]
  refine ⟨0,0,0,0,1,1,one_ne_zero,?_⟩
  simp [mirror,reverse]

-- A positive partner would repeat the simple root for d=1.
#guard regular 1 3 t1 == false
#guard regular 1 (-3) t1 == true
-- A non-root must fail the simple-root test; a simple root must fail regularity.
#guard simple 0 0 t1 == false
#guard regular 0 0 t0 == false
#guard simple 1 3 t1
-- Damage one input entry, change the point, and give elimination a false inverse.
#guard valid 210 (U.set! 0 699) == false
#guard simple 1 3 ⟨97,1338⟩ == false
#guard (runPacked (fun _ => (0:ℚ)) coverQ).isNone
#print axioms empty_case

theorem empty_order : HasOrderData 0 := (order_data_iff 0).mpr empty_case
#print axioms empty_order

open Paper

-- A constant disk cannot satisfy the boundary condition.
theorem constant_rejected (y : Ball) : ¬ ProperFlat (fun _ => y) := by
  intro h
  let center : Paper.Disk := ⟨(0,0),by norm_num [Paper.sq]⟩
  let east : Paper.Disk := ⟨(1,0),by norm_num [Paper.sq]⟩
  have hone : rim east := by norm_num [rim,east,Paper.sq]
  have hzero : ¬rim center := by norm_num [rim,center,Paper.sq]
  exact hzero ((h.2.1 center).mp ((h.2.1 east).mpr hone))

-- Changing one overpass is detected even with valid label counts.
#guard labelsOK (pd.set! 0 (1,6,2,7))
#guard dtRows (pd.set! 0 (1,6,2,7)) != census.map (fun x => [x])
#guard !(labelsOK (pd.set! 0 (1,7,3,6)))
#guard !(labelsOK (#[] : PD))
#guard (Run.mer (Multiplicative.ofAdd (3:ℤ)) ^ 4).atSheet 0 == 1
#guard (Run.mer (Multiplicative.ofAdd (3:ℤ)) ^ 5).atSheet 0 == Multiplicative.ofAdd (3:ℤ)
#print axioms constant_rejected
#print axioms Paper.unknot_bounds
