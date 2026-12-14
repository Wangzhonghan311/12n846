module

import all Init.Data.Array.Basic
public import Knot846.Exact
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

@[expose] public section

/-! KnotInfo PD, numbered Wirtinger arcs, and the integral relation matrix.
This checks the combinatorics of the supplied diagram. The identification of
the resulting group with the branched cover uses topology outside this file. -/
namespace Knot846
open Matrix Module

def pd : Array (ℕ × ℕ × ℕ × ℕ) :=
  #[(1,7,2,6),(12,4,13,3),(14,5,15,6),(7,16,8,17),
    (22,10,23,9),(20,12,21,11),(18,13,19,14),(15,24,16,1),
    (2,17,3,18),(4,20,5,19),(10,22,11,21),(8,24,9,23)]

def arc (k : ℕ) : ℕ :=
  (pd.filter (fun r => r.1 < k)).size % 12

def relators := pd.map (fun (a,b,c,d) =>
  if d = b%24 + 1 then (arc b,arc a,arc c) else (arc b,arc c,arc a))

theorem pd_relators : relators = crossings ∧
    (pd.all fun (a,b,c,d) => decide (c = a%24 + 1 ∧ (d = b%24 + 1 ∨ b = d%24 + 1) ∧
      arc b = arc d)) = true := by decide +kernel

abbrev I55 := Fin 55
abbrev Lattice := I55 → ℤ

/-- The intended unsorted formula, read in the PD order. -/
def diagramMatrix {R : Type} [CommRing R] (p : ℕ → ℕ → R) (t : R) : Sq R 55 :=
  .of fun r k =>
    let j := r.val / 11
    let (w,x,y) := relators[r.val%11]?.getD (0,0,0)
    let s := if j = 4 then t else 1
    hit j w k.val 1 - hit j y k.val 1 +
      hit (j+1) x k.val (s * p j w) - hit (j+1) w k.val (s * p j y)

theorem block_eq {R : Type} [CommRing R] (p : ℕ → ℕ → R) (t : R) :
    block p t = (diagramMatrix p t).submatrix row col := by
  ext i j
  simp only [block, unpack, Matrix.of_apply, dataBlock, Vector.getElem_ofFn, entryArray,
    lookup_stash, submatrix_apply, diagramMatrix, pd_relators.1, ite_mul, one_mul]

def relationMatrix : Sq ℤ 55 := diagramMatrix (fun _ _ => 1) 1
def relations : Submodule ℤ Lattice := Submodule.span ℤ (Set.range relationMatrix.row)
abbrev Presented := Lattice ⧸ relations

theorem abs_relations (h : cover.det = -491401) :
    relationMatrix.det.natAbs = 701^2 := by
  let r := Equiv.ofBijective row row_bijective
  let c := Equiv.ofBijective col col_bijective
  have he : cover = reindex r.symm c.symm relationMatrix := by
    rw [cover,block_eq,reindex_apply]
    rfl
  have e := abs_det_reindex r.symm c.symm relationMatrix
  rw [← he,h] at e
  rw [← Int.natAbs_abs,← e]
  decide

theorem card_presented (h : cover.det = -491401) :
    Nat.card Presented = 701^2 := by
  have habs := abs_relations h
  have hd : relationMatrix.det ≠ 0 := by
    intro hz
    rw [hz] at habs
    exact (by decide : (0:ℤ).natAbs ≠ 701^2) habs
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hd
  have hh := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ I55)
    relations (Basis.span hli)
  have he : (Pi.basisFun ℤ I55).toMatrix
      (fun i => ((Basis.span hli) i : Lattice)) = relationMatrix.transpose := by
    ext i j
    rw [Basis.toMatrix_apply,Pi.basisFun_repr,Basis.span_apply]
    rfl
  rw [← hh,Basis.det_apply]
  change ((Pi.basisFun ℤ I55).toMatrix (fun i => ((Basis.span hli) i : Lattice))).det.natAbs = _
  rw [he,det_transpose,habs]

def levels (i : I55) : F × F :=
  ((210:F)^(i.val/11) * U[i.val%11]?.getD 0,
   (464:F)^(i.val/11) * V[i.val%11]?.getD 0)

def charMap : Lattice →ₗ[ℤ] F × F where
  toFun x := ∑ i, x i • levels i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_assoc]

theorem charMap_single (i : I55) (a : ℤ) :
    charMap (Pi.single i a) = a • levels i := by
  simp [charMap,Pi.single_apply]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem charMap_rel : ∀ i : I55, charMap (relationMatrix.row i) = 0 := by
  decide +kernel

theorem charMap_trivial : relations ≤ LinearMap.ker charMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact LinearMap.mem_ker.mpr (charMap_rel i)

def coordinates : Presented →ₗ[ℤ] F × F :=
  relations.liftQ charMap charMap_trivial
end Knot846

namespace Knot846

theorem coordinates_surjective : Function.Surjective coordinates := by
  rintro ⟨x,y⟩
  let b := (x-y) / (210-464)
  let a := x - 210*b
  let v : Lattice := Pi.single 10 (a.val : ℤ) + Pi.single 21 (b.val : ℤ)
  refine ⟨Submodule.Quotient.mk v, ?_⟩
  rw [coordinates, Submodule.liftQ_apply]
  have ha : ((a.val : ℤ) : F) = a := by simp
  have hb : ((b.val : ℤ) : F) = b := by simp
  have hh : b * (210-464) = x-y := div_mul_cancel₀ _ (by decide : (210:F) - 464 ≠ 0)
  rw [show v = _ + _ from rfl, map_add,charMap_single,charMap_single,
    show levels 10 = (1,1) by decide +kernel, show levels 21 = (210,464) by decide +kernel]
  apply Prod.ext
  · change (a.val:ℤ) • (1:F) + (b.val:ℤ) • (210:F) = x
    rw [zsmul_eq_mul,zsmul_eq_mul,ha,hb]
    dsimp only [a]
    ring
  · change (a.val:ℤ) • (1:F) + (b.val:ℤ) • (464:F) = y
    rw [zsmul_eq_mul,zsmul_eq_mul,ha,hb]
    calc
      _ = x - b * (210-464) := by dsimp only [a]; ring
      _ = y := by rw [hh]; ring

theorem coordinates_bijective (h : cover.det = -491401) :
    Function.Bijective coordinates := by
  have hc := card_presented h
  let _ := Nat.finite_of_card_ne_zero (show Nat.card Presented ≠ 0 by rw [hc]; decide)
  refine (Nat.bijective_iff_surjective_and_card coordinates).mpr ⟨coordinates_surjective,?_⟩
  rw [hc,Nat.card_prod,Nat.card_zmod]
  decide

def generator (i : I55) : Presented :=
  Submodule.Quotient.mk (Pi.single i (1:ℤ))

theorem coordinates_generator (i : I55) : coordinates (generator i) = levels i := by
  rw [coordinates,generator,Submodule.liftQ_apply,charMap_single,one_smul]

def layerNext (i : I55) : I55 := ⟨(i.val + 11) % 55, Nat.mod_lt _ (by decide)⟩
def eigenStep (v : F × F) : F × F := (210*v.1,464*v.2)

theorem coordinates_deck (i : I55) :
    coordinates (generator (layerNext i)) = eigenStep (coordinates (generator i)) := by
  rw [coordinates_generator,coordinates_generator]
  exact (show ∀ j : I55, levels (layerNext j) = eigenStep (levels j) by decide +kernel) i

/-- The two character coefficients range over all characters, uniquely. -/
theorem all_characters (h : cover.det = -491401) (χ : Presented →+ F) :
    ∃! ab : F × F, ∀ v, χ v = ab.1 * (coordinates v).1 + ab.2 * (coordinates v).2 := by
  let e := AddEquiv.ofBijective coordinates (coordinates_bijective h)
  let g := χ.comp e.symm.toAddMonoidHom
  let x := g (1,0)
  let y := g (0,1)
  have hval (u v : F) : g (u,v) = x * u + y * v := by
    have huv : (u,v) = u.val • ((1,0):F × F) + v.val • ((0,1):F × F) := by
      simp [Prod.smul_mk, nsmul_eq_mul]
    rw [huv,map_add,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [mul_comm u,mul_comm v]
  have hv (v : Presented) : χ v = x * (coordinates v).1 + y * (coordinates v).2 := by
    change χ v = x * (e v).1 + y * (e v).2
    rw [← hval,Prod.mk.eta]
    change χ v = χ (e.symm (e v))
    rw [e.symm_apply_apply]
  refine ⟨(x,y),hv,?_⟩
  rintro ⟨a,b⟩ hab
  obtain ⟨v,hv'⟩ := coordinates_surjective (1,0)
  obtain ⟨w,hw'⟩ := coordinates_surjective (0,1)
  apply Prod.ext
  · simpa [hv'] using (hab v).symm.trans (hv v)
  · simpa [hw'] using (hab w).symm.trans (hv w)

end Knot846
