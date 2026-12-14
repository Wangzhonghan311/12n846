module
import all Init.Data.Array.Basic
public import Paper.Schreier
@[expose] public section
/-! Identify the abelianization after killing the filled slope.
No hypothesis about the order, rank or coordinates of the filled group. -/
namespace Paper
open Knot846
noncomputable section

variable {P : Exterior} {n : ℕ}
structure Filling (P : Exterior) where
  H : Type
  [grp : AddCommGroup H]
  q : P.K → H
  mul : ∀ a b, q (a*b) = q a + q b
  kill : q P.z = 0
  onto : Function.Surjective q
  factor : ∀ (A : Type) [AddCommGroup A] (v : P.K → A),
    (∀ a b, v (a*b) = v a + v b) → v P.z = 0 → ∃ f : H →+ A, ∀ x, f (q x) = v x
attribute [instance] Filling.grp

def additive {G D : Type} [Group G] [AddCommGroup D] (q : G → D)
    (hm : ∀ x y, q (x*y) = q x + q y) : G →* Multiplicative D where
  toFun x := Multiplicative.ofAdd (q x)
  map_one' := by
    have h := hm 1 1
    rw [one_mul] at h
    exact congrArg Multiplicative.ofAdd (add_left_cancel (h.symm.trans (add_zero _).symm))
  map_mul' x y := congrArg Multiplicative.ofAdd (hm x y)

theorem q_one (Q : Filling P) : Q.q 1 = 0 := by
  have h := Q.mul 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def eAt (j i : ℕ) : Lattice :=
  if h : j*11+i < 55 ∧ i < 11 then Pi.single (⟨j*11+i,h.1⟩ : I55) 1 else 0

theorem eAt_class (j i : ℕ) : relations.mkQ (eAt j i) = generatorAt j i := by
  unfold eAt generatorAt
  split
  · rfl
  · exact map_zero _

theorem eAt_hit (j i : ℕ) (l : I55) (hj : j < 5) :
    eAt j i l = hit j i l.val (1:ℤ) := by
  by_cases hi : i < 11
  · rw [eAt,dite_eq_left (show j*11+i < 55 ∧ i < 11 by omega)]
    simp [Pi.single_apply,hit,hi,Fin.ext_iff,Nat.mod_eq_of_lt hj,mul_comm j 11]
  · simp [hit,eAt,hi]

theorem row_formula : ∀ k : I55,
    let j := k.val / 11
    let (w,x,y) := cross (k.val%11)
    relationMatrix.row k =
      eAt j w + eAt ((j+1)%5) x - eAt j y - eAt ((j+1)%5) w := by
  intro k
  funext l
  have hj : k.val / 11 < 5 := by omega
  have hn : (k.val / 11 + 1)%5 < 5 := by omega
  simp only [Pi.sub_apply,Pi.add_apply,eAt_hit _ _ _ hj,eAt_hit _ _ _ hn,
    relationMatrix,diagramMatrix,Matrix.row,Matrix.of_apply,ite_self,one_mul,Option.getD,
    hit,Nat.mod_mod]
  abel

theorem sum_expansion {I D : Type} [Fintype I] [DecidableEq I] [AddCommGroup D]
    (v : I → D) : ∑ i, Pi.single i (v i) = v := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem presented_ext {D : Type} [AddCommGroup D] (f g : Presented →+ D)
    (h : ∀ i, f (generator i) = g (generator i)) : f = g := by
  ext x
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective relations x
  have hv : (Submodule.Quotient.mk v : Presented) = ∑ i, v i • generator i := by
    change relations.mkQ v = _
    conv_lhs => rw [← sum_expansion v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show Pi.single i (v i) = v i • (Pi.single i 1 : Lattice) by
      ext j; simp [Pi.single_apply],map_zsmul]
    rfl
  rw [hv,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,map_zsmul,h]

namespace Base
variable (A : Base P n) (Q : Filling P)

def valAt (r : Fin n) (j i : ℕ) := Q.q (A.letter (.arc r j i))

theorem val_rel (r : Fin n) (k : I55) :
    let j := k.val / 11
    let (w,x,y) := cross (k.val%11)
    A.valAt Q r j w + A.valAt Q r ((j+1)%5) x =
    A.valAt Q r j y + A.valAt Q r ((j+1)%5) w := by
  have h := congrArg Q.q (A.rel_lift r k)
  have hv : A.letter .meridianPower = P.z := rfl
  by_cases he : k.val/11=4 <;>
    simpa only [wordPair,side,cross,evalW,he,ite_true,ite_false,List.nil_append,
      List.cons_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      Q.mul,hv,Q.kill,zero_add,valAt] using h

def fromFree (r : Fin n) : Lattice →ₗ[ℤ] Q.H where
  toFun v := ∑ i : I55, v i • A.valAt Q r (i.val/11) (i.val%11)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem free_at (r : Fin n) (j i : ℕ) (hj : j < 5) :
    A.fromFree Q r (eAt j i) = A.valAt Q r j i := by
  by_cases hi : i < 11
  · rw [eAt,dite_eq_left (show j*11+i < 55 ∧ i < 11 by omega)]
    simp [fromFree,Pi.single_apply,ite_smul,show (j*11+i)/11=j by omega,
      show (j*11+i)%11=i by omega]
  · simp [eAt,hi,valAt,A.trivial_last r j i hj (by omega),q_one]

theorem factor_rows (r : Fin n) : relations ≤ LinearMap.ker (A.fromFree Q r) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [row_formula]
  have hj : k.val/11 < 5 := by omega
  have hn : (k.val/11+1)%5 < 5 := by omega
  rw [map_sub,map_sub,map_add,A.free_at Q r _ _ hj,A.free_at Q r _ _ hn,
    A.free_at Q r _ _ hj,A.free_at Q r _ _ hn,sub_sub,sub_eq_zero]
  exact A.val_rel Q r k

def onCopy (r : Fin n) : Presented →+ Q.H :=
  (relations.liftQ (A.fromFree Q r) (A.factor_rows Q r)).toAddMonoidHom

theorem onCopy_at (r : Fin n) (j i : ℕ) (hj : j < 5) :
    A.onCopy Q r (generatorAt j i) = A.valAt Q r j i := by
  rw [← eAt_class]
  exact A.free_at Q r j i hj

def forward : GroupN n →+ Q.H :=
  AddMonoidHom.mk' (fun x => ∑ r, A.onCopy Q r (x r))
    (by intro x y; simp [Finset.sum_add_distrib])

theorem forward_single (r : Fin n) (x : Presented) :
    A.forward Q (Pi.single r x) = A.onCopy Q r x := by
  change ∑ s, A.onCopy Q s ((Pi.single r x : GroupN n) s) = _
  simp [Pi.single_apply,apply_ite (A.onCopy Q _)]

theorem forward_gen (r : Fin n) (j i : ℕ) (hj : j < 5) :
    A.forward Q (Pi.single r (generatorAt j i)) = A.valAt Q r j i :=
  (A.forward_single Q _ _).trans (A.onCopy_at Q _ _ _ hj)
end Base
end
end Paper
