module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A certifying determinant computation for arbitrary commutative rings.
The inverse oracle need not be correct. A failed pivot returns none.
The last pivot can be a zero divisor, which is essential for dual numbers. -/
namespace Knot846
open Matrix Finset
abbrev Sq (R : Type) (m : ℕ) := Matrix (Fin m) (Fin m) R

variable {R : Type} [CommRing R] {n : ℕ}

/-- Simultaneously add to selected rows a multiple of row zero. -/
def clearRows (M : Sq R (n+1)) (v : Fin (n+1) → R)
    (S : Finset (Fin (n+1))) : Sq R (n+1) :=
  .of fun i j => if i ∈ S then M i j + v i * M 0 j else M i j

theorem clearRows_det (M : Sq R (n+1)) (v : Fin (n+1) → R)
    (S : Finset (Fin (n+1))) (h : 0 ∉ S) : (clearRows M v S).det = M.det := by
  induction S using Finset.induction_on with
  | empty =>
    have hM : clearRows M v ∅ = M := by ext; simp [clearRows]
    rw [hM]
  | @insert i S hi ih =>
    obtain ⟨hi0,hS⟩ := not_or.mp (mt mem_insert.mpr h)
    let N := clearRows M v S
    have eq : clearRows M v (insert i S) = N.updateRow i (N i + v i • N 0) := by
      ext k j
      by_cases hk : k = i
      · subst k
        simp [N,clearRows,hi,hS]
      · simp [updateRow_apply,N,clearRows,hk]
    rw [eq, det_updateRow_add_smul_self _ (Ne.symm hi0), ih hS]

variable [DecidableEq R]

def lower (M : Sq R (n+1)) (u : R) : Sq R n :=
  .of (fun i =>
    let r := M i.succ
    let c := -(r 0 * u)
    if c = 0 then fun j => r j.succ
    else fun j =>
      let b := M 0 j.succ
      if b = 0 then r j.succ else r j.succ + c * b)

theorem lower_entry (M : Sq R (n+1)) (u : R) (i j : Fin n) :
    lower M u i j = M i.succ j.succ + -(M i.succ 0 * u) * M 0 j.succ := by
  simp only [lower,of_apply]
  split
  · rename_i h
    rw [h,zero_mul,add_zero]
  · dsimp only
    split
    · rename_i h
      rw [h,mul_zero,add_zero]
    · rfl

theorem pivot (M : Sq R (n+1)) (u : R) (hu : u * M 0 0 = 1) :
    M.det = M 0 0 * (lower M u).det := by
  let v := fun i => -(M i 0 * u)
  let S : Finset (Fin (n+1)) := univ.erase 0
  let B := clearRows M v S
  have hB : B.det = M.det := clearRows_det M v _ (notMem_erase _ _)
  have h0 : B 0 0 = M 0 0 := by simp [B,clearRows,S]
  have hm : B.submatrix (Fin.succAbove 0) Fin.succ = lower M u := by
    ext i j
    simp [B,clearRows,S,lower_entry,v]
  have hz (i : Fin (n+1)) (hi : i ≠ 0) : B i 0 = 0 := by
    simp [B,clearRows,S,hi,v,mul_assoc,hu]
  rw [← hB,det_succ_column_zero, sum_eq_single_of_mem 0 (mem_univ _)
    (fun i _ hi => by rw [hz i hi, mul_zero,zero_mul]),h0,hm]
  simp

/-- Reverse each row so unchanged rows can be reused when removing the first
column. Only the first n stored entries are read by an n-dimensional matrix. -/
abbrev Packed (R : Type) (n : ℕ) := Vector (Array R) n
def stash (f : Fin n → R) : Array R := Array.ofFn (fun i : Fin n => f i.rev)
def lookup (a : Array R) (j : Fin n) : R := a[j.rev.val]?.getD 0

omit [DecidableEq R] in
@[simp] theorem lookup_stash (f : Fin n → R) (j : Fin n) :
    lookup (stash f) j = f j := by
  unfold lookup stash
  rw [Array.getElem?_eq_getElem (by rw [Array.size_ofFn]; exact j.rev.isLt),Array.getElem_ofFn]
  change f j.rev.rev = _
  rw [Fin.rev_rev]

def pack (M : Sq R n) : Packed R n := Vector.ofFn fun i => stash (M i)
def unpack (B : Packed R n) : Sq R n := .of fun i j => lookup B[i.val] j

omit [DecidableEq R] in
@[simp] theorem unpack_pack (M : Sq R n) : unpack (pack M) = M := by
  ext i j
  simp [pack,unpack]

def shrink (B : Packed R (n+1)) (u : R) : Packed R n :=
  Vector.ofFn fun i =>
    let r := B[i.succ.val]
    let a := lookup r (0 : Fin (n+1))
    if a = 0 then r
    else
      let c := -(a*u)
      stash fun j : Fin n =>
        let b := lookup B[0] j
        if b = 0 then lookup r j else lookup r j + c*b

omit [DecidableEq R] in
theorem lookup_tail (r : Array R) (j : Fin n) : lookup r j.succ = lookup r j := by
  simp [lookup,Fin.rev_succ]

theorem shrink_correct (B : Packed R (n+1)) (u : R) :
    unpack (shrink B u) = lower (unpack B) u := by
  ext i j
  rw [lower_entry]
  simp only [unpack,of_apply,shrink,Vector.getElem_ofFn,Fin.val_zero,Fin.val_succ,lookup_tail]
  split
  · rename_i h
    simp [h]
  · rw [lookup_stash]
    split
    · rename_i h
      simp [h]
    · rfl

def runPacked (inv : R → R) : {m : ℕ} → Packed R m → Option R
  | 0, _ => some 1
  | 1, M => some (unpack M 0 0)
  | _m+2, M =>
    let p := unpack M 0 0
    let u := inv p
    if u * p = 1 then (runPacked inv (shrink M u)).map (p * ·)
    else none

theorem runPacked_correct (inv : R → R) {m : ℕ} (M : Packed R m) {v : R}
    (h : runPacked inv M = some v) : (unpack M).det = v := by
  induction m using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    match m with
    | 0 => simpa [runPacked,det_isEmpty] using h
    | 1 => simpa [runPacked,det_fin_one] using h
    | k+2 =>
      rw [runPacked] at h
      dsimp only at h
      split at h
      · rename_i hu
        obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
        have hh := ih (k+1) (Nat.lt_succ_self _) _ hw
        rw [shrink_correct] at hh
        rw [pivot _ _ hu, hh]
      · contradiction

def detRun (inv : R → R) (M : Sq R n) : Option R := runPacked inv (pack M)

theorem detRun_correct (inv : R → R) (M : Sq R n) {v : R}
    (h : detRun inv M = some v) : M.det = v := by
  simpa only [unpack_pack] using runPacked_correct inv (pack M) h
end Knot846
