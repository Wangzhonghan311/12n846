module

public import Knot846.Data

@[expose] public section

/-! Meaning of the two tests, including singular determinants.
A jet with zero constant part and nonzero nilpotent part certifies multiplicity 1. -/
namespace Knot846
open Polynomial

def reduceJet : Jet →+* K where
  toFun z := z.re
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by simp

theorem reduce_at (t : K) (p : K[X]) : (jetMap t p).re = p.eval t := by
  have h : reduceJet.comp (jetMap t) = evalRingHom t := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [jetMap,reduceJet]
    · simp [jetMap,reduceJet]
  exact DFunLike.congr_fun h p

theorem jet_at_sq (t : K) : jetMap t ((X - C t)^2) = 0 := by
  rw [map_pow,map_sub]
  simp only [jetMap,coe_eval₂RingHom,eval₂_X,eval₂_C]
  ext <;> simp [sq]

theorem jet_one {t : K} {p : K[X]} (h0 : (jetMap t p).re = 0)
    (h1 : (jetMap t p).im ≠ 0) : p ≠ 0 ∧ rootMultiplicity t p = 1 := by
  have hp : p ≠ 0 := by
    intro h
    apply h1
    rw [h,map_zero]
    rfl
  refine ⟨hp,?_⟩
  have hpos := (rootMultiplicity_pos hp (x := t)).mpr (by
    rw [reduce_at] at h0
    exact h0)
  have hlt : ¬2 ≤ rootMultiplicity t p := by
    intro h
    obtain ⟨q,hq⟩ := (le_rootMultiplicity_iff hp).mp h
    apply h1
    rw [hq,map_mul,jet_at_sq,zero_mul]
    rfl
  omega

theorem simple_sound {a b : F} {t : K} (h : simple a b t = true) :
    D a b ≠ 0 ∧ rootMultiplicity t (D a b) = 1 := by
  unfold simple at h
  split at h
  · exact False.elim (Bool.false_ne_true h)
  · rename_i v hv
    have hdet := runPacked_correct _ _ hv
    have he : jetMap t (D a b) = v := (jet_det _ _ _).trans hdet
    rw [decide_eq_true_eq] at h
    apply jet_one <;> rw [he]
    · exact h.1
    · exact h.2

theorem regular_sound {a b : F} {t : K} (h : regular a b t = true) :
    D a b ≠ 0 ∧ rootMultiplicity t (D a b) = 0 := by
  unfold regular at h
  split at h
  · exact False.elim (Bool.false_ne_true h)
  · rename_i v hv
    have he : (D a b).eval t = v := (point_det _ _ _).trans (runPacked_correct _ _ hv)
    have hn : (D a b).eval t ≠ 0 := he.symm ▸ of_decide_eq_true h
    refine ⟨fun hD => hn ?_, rootMultiplicity_eq_zero hn⟩
    rw [hD,eval_zero]

theorem cover_det_of_run (h : runPacked (·⁻¹) coverQ = some (-491401)) :
    cover.det = -491401 := by
  apply (Int.cast_injective (α := ℚ))
  change (Int.castRingHom ℚ) cover.det = _
  rw [cover,RingHom.map_det,block_map]
  simp only [map_one,Int.cast_neg,Int.cast_ofNat]
  exact runPacked_correct _ _ h
end Knot846
