module

import all Init.Data.Array.Basic
public import Knot846.Elim
public import Knot846.Parity
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-! Exact formulas (1) and (2). The rows and columns are permuted once,
before computing any determinant. Both permutations are certified bijections.
No polynomial coefficients or determinant evaluations are supplied as input. -/
namespace Knot846
open Polynomial Matrix
instance prime2803 : Fact (Nat.Prime 2803) := ⟨by norm_num⟩
abbrev Base := ZMod 2803
set_option maxHeartbeats 2000000 in
instance irred : Fact (∀ r : Base, r ^ 2 ≠ (-1 : Base) + 0 * r) := ⟨by decide +kernel⟩
abbrev K := QuadraticAlgebra Base (-1) 0
abbrev Jet := QuadraticAlgebra K 0 0

def root : K := ⟨488,726⟩
def t0 : K := ⟨1947,2530⟩
def t1 : K := ⟨97,1339⟩
def U : Array F := #[700,115,673,565,538,539,540,649,680,5,1,0]
def V : Array F := #[700,525,25,134,160,161,162,54,167,140,1,0]

/-- The last crossing is redundant and is omitted in the matrix,
but included in the character test. -/
def crossings : Array (ℕ × ℕ × ℕ) :=
  #[(3,1,0),(2,7,6),(3,7,8),(9,3,4),(5,0,11),(6,11,10),
    (7,9,10),(0,8,9),(9,1,2),(10,3,2),(11,6,5),(0,5,4)]
def valid (a : F) (u : Array F) : Bool :=
  u.size == 12 && u[11]?.getD 1 == 0 && u[10]?.getD 0 == 1 &&
  crossings.all fun (w,x,y) => u[y]?.getD 0 ==
    u[w]?.getD 0 + a * (u[x]?.getD 0 - u[w]?.getD 0)

theorem eigen_checks : valid 210 U = true ∧ valid 464 V = true ∧
    (210 : F)^5 = 1 ∧ (464 : F)^5 = 1 ∧ (210 : F)*464 = 1 ∧
    (210 : F) ≠ 464 ∧ (210 : F) ≠ 1 ∧ (464 : F) ≠ 1 := by decide +kernel

def rowOrder : Vector (Fin 55) 55 := #v[3, 14, 25, 36, 47, 10, 21, 32, 43, 54, 0, 2, 7, 11, 18, 22, 29, 33, 40, 44, 4, 15, 26, 37, 48, 5, 16, 27, 38, 49, 9, 1, 12, 20, 23, 31, 34, 45, 42, 53, 6, 17, 28, 39, 50, 8, 13, 19, 24, 30, 35, 41, 46, 51, 52]
def colOrder : Vector (Fin 55) 55 := #v[4, 15, 26, 37, 48, 5, 16, 27, 38, 49, 12, 8, 19, 23, 30, 34, 41, 45, 52, 1, 11, 22, 33, 44, 0, 10, 21, 32, 43, 54, 14, 18, 29, 25, 40, 36, 51, 7, 47, 3, 20, 31, 42, 53, 9, 2, 6, 13, 17, 24, 28, 35, 39, 50, 46]
def row (i : Fin 55) := rowOrder[i.val]
def col (i : Fin 55) := colOrder[i.val]

set_option maxHeartbeats 4000000 in
theorem row_bijective : Function.Bijective row := by
  apply Finite.injective_iff_bijective.mp
  intro i j
  exact (show ∀ i j, row i = row j → i = j by decide +kernel) i j
set_option maxHeartbeats 4000000 in
theorem col_bijective : Function.Bijective col := by
  apply Finite.injective_iff_bijective.mp
  intro i j
  exact (show ∀ i j, col i = col j → i = j by decide +kernel) i j

def phase (a b : F) (j i : ℕ) : K :=
  root ^ (a * 210^j * U[i]?.getD 0 + b * 464^j * V[i]?.getD 0).val

/-- Column of e_(j,i). Column 11 on any layer is absent. -/
def hit {R : Type} [Zero R] (l i k : ℕ) (v : R) : R :=
  if i < 11 ∧ k = 11*(l%5) + i then v else 0

def entryArray {R : Type} [CommRing R] (p : ℕ → ℕ → R) (t : R) (r : Fin 55) :
    Array R :=
  let j := r.val / 11
  let (w,x,y) := crossings[r.val%11]?.getD (0,0,0)
  let pw := p j w
  let py := p j y
  let tw := if j = 4 then t * pw else pw
  let ty := if j = 4 then t * py else py
  stash fun c : Fin 55 =>
    let k := col c
    hit j w k.val 1 - hit j y k.val 1 +
    hit (j+1) x k.val tw - hit (j+1) w k.val ty

def dataBlock {R : Type} [CommRing R] (p : ℕ → ℕ → R) (t : R) : Packed R 55 :=
  Vector.ofFn fun i : Fin 55 => entryArray p t (row i)
def block {R : Type} [CommRing R] (p : ℕ → ℕ → R) (t : R) : Sq R 55 :=
  unpack (dataBlock p t)

theorem block_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : ℕ → ℕ → R) (t : R) :
    φ.mapMatrix (block p t) = block (fun j i => φ (p j i)) (φ t) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, block, Matrix.of_apply,
    unpack, dataBlock, Vector.getElem_ofFn, entryArray, lookup_stash, hit, map_add, map_sub, apply_ite φ, map_zero, map_one, map_mul]

noncomputable def fox (a b : F) : Sq K[X] 55 :=
  block (fun j i => C (phase a b j i)) X
noncomputable def D (a b : F) : K[X] := (fox a b).det

def atPoint (a b : F) (t : K) : Sq K 55 := block (phase a b) t
def atJet (a b : F) (t : K) : Sq Jet 55 :=
  block (fun j i => (algebraMap K Jet) (phase a b j i)) (⟨t,1⟩ : Jet)
noncomputable def jetMap (t : K) := eval₂RingHom (algebraMap K Jet) (⟨t,1⟩ : Jet)

theorem point_det (a b : F) (t : K) :
    (D a b).eval t = (atPoint a b t).det := by
  rw [← coe_evalRingHom]
  rw [D, fox, RingHom.map_det,block_map]
  simp [atPoint]

theorem jet_det (a b : F) (t : K) :
    jetMap t (D a b) = (atJet a b t).det := by
  rw [D, fox, RingHom.map_det,block_map]
  simp [atJet,jetMap]

def cover : Sq ℤ 55 := block (fun _ _ => 1) 1
def coverQ : Packed ℚ 55 := dataBlock (fun _ _ => 1) 1

def jetInv (z : Jet) : Jet :=
  let u := z.re⁻¹
  ⟨u, -(z.im * u * u)⟩

def regular (a b : F) (t : K) : Bool :=
  match runPacked (·⁻¹) (dataBlock (phase a b) t) with
  | none => false
  | some v => decide (v ≠ 0)

def simple (a b : F) (t : K) : Bool :=
  match runPacked jetInv (dataBlock (fun j i => (algebraMap K Jet) (phase a b j i)) ⟨t,1⟩) with
  | none => false
  | some z => decide (z.re = 0 ∧ z.im ≠ 0)

end Knot846
