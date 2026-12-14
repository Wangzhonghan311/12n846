module
public import Knot846
public import Mathlib.Tactic.Group
@[expose] public section
/-! A marked exterior group. The five-fold subgroup is an actual kernel.
The exponent homomorphism is written additively. -/
namespace Paper
open Knot846

structure Exterior where
  G : Type
  [grp : Group G]
  m : G
  len : G → ℤ
  mul : ∀ g h, len (g*h) = len g + len h
  mer : len m = 1
attribute [instance] Exterior.grp

abbrev Sheet := ZMod 5
namespace Exterior
variable (P : Exterior)

@[simp] theorem len_one : P.len 1 = 0 := by
  have h := P.mul 1 1
  rw [one_mul] at h
  omega

@[simp] theorem len_inv (g : P.G) : P.len g⁻¹ = -P.len g := by
  have h := P.mul g g⁻¹
  rw [mul_inv_cancel,len_one] at h
  omega

@[simp] theorem len_pow (j : ℕ) : P.len (P.m^j) = j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,P.mul,ih,P.mer]; simp

def off (g : P.G) : Sheet := (P.len g : Sheet)
@[simp] theorem off_mul (g h : P.G) : P.off (g*h) = P.off g + P.off h := by
  simp [off,P.mul]
@[simp] theorem off_mer : P.off P.m = 1 := by simp [off,P.mer]
@[simp] theorem off_pow (j : ℕ) : P.off (P.m^j) = j := by simp [off]
@[simp] theorem off_inv (g : P.G) : P.off g⁻¹ = - P.off g := by simp [off]
@[simp] theorem off_one : P.off 1 = 0 := by simp [off]

def ker5 : Subgroup P.G where
  carrier := {g | P.off g = 0}
  one_mem' := P.off_one
  mul_mem' {g h} hg hh := (P.off_mul g h).trans (by rw [show P.off g = 0 from hg,zero_add]; exact hh)
  inv_mem' {g} hg := (P.off_inv g).trans (by rw [show P.off g = 0 from hg,neg_zero])

abbrev K := ↥P.ker5
@[simp] theorem off_k (g : P.K) : P.off g.val = 0 := g.property

def z : P.K := ⟨P.m^5, by change P.off _ = _; rw [off_pow]; decide⟩
def s (j : ℕ) (g : P.G) (h : P.len g = 1) : P.K :=
  ⟨P.m^j * g * (P.m^(j+1))⁻¹, by
    change P.off _ = 0
    rw [off_mul,off_mul,off_inv,off_pow,off_pow,show P.off g = 1 by simp [off,h]]
    simp⟩
theorem s_mer (j : ℕ) : P.s j P.m P.mer = 1 := by
  apply Subtype.ext
  change P.m^j * P.m * (P.m^(j+1))⁻¹ = 1
  rw [← pow_succ,mul_inv_cancel]

def degree (g : P.K) : ℤ := P.len g.val / 5
theorem five_degree (g : P.K) : 5 * P.degree g = P.len g.val :=
  Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (P.off_k g))
theorem degree_mul (g h : P.K) : P.degree (g*h) = P.degree g + P.degree h := by
  have a := P.five_degree (g*h)
  change 5 * _ = P.len (g.val*h.val) at a
  rw [P.mul] at a
  have := P.five_degree g
  have := P.five_degree h
  omega
@[simp] theorem degree_z : P.degree P.z = 1 := by
  change P.len (P.m^5) / 5 = 1
  rw [len_pow]; decide
@[simp] theorem degree_s (j : ℕ) (g : P.G) (h : P.len g = 1) :
    P.degree (P.s j g h) = 0 := by
  change P.len (P.m^j * g * (P.m^(j+1))⁻¹) / 5 = 0
  rw [P.mul,P.mul,h,len_inv,len_pow,len_pow]
  simp

def track (j : Sheet) (g : P.G) : P.K :=
  ⟨P.m^j.val * g * (P.m^(j+P.off g).val)⁻¹, by
    change P.off _ = 0
    rw [off_mul,off_mul,off_inv,off_pow,off_pow,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    simp⟩

theorem track_mul (j : Sheet) (g h : P.G) :
    P.track j (g*h) = P.track j g * P.track (j + P.off g) h := by
  apply Subtype.ext
  simp only [track,Subgroup.coe_mul,off_mul,add_assoc]
  group

theorem track_k (g : P.K) : P.track 0 g.val = g := by
  apply Subtype.ext
  simp [track]

theorem track_step (j : Sheet) (g : P.G) (h : P.len g = 1) :
    P.track j g = P.s j.val g h * (if j.val = 4 then P.z else 1) := by
  have he : P.off g = 1 := by simp [off,h]
  have step : ∀ k : Sheet, (k+1).val = if k.val = 4 then 0 else k.val+1 := by decide
  by_cases hj : j.val = 4
  · apply Subtype.ext
    simp [track,s,z,he,step,hj,mul_assoc]
  · apply Subtype.ext
    simp [track,s,he,step,hj]
end Exterior

/-- The finite wreath product, with the starting sheet acting on the right. -/
structure Run (H : Type) where
  d : Sheet
  atSheet : Sheet → H
namespace Run
variable {H : Type} [Group H]
omit [Group H] in
@[ext] theorem ext {a b : Run H} (hd : a.d=b.d) (hf : ∀ j, a.atSheet j=b.atSheet j) :
    a = b := by
  cases a; cases b
  simp_all; exact funext hf

instance : Group (Run H) where
  one := ⟨0,fun _ => 1⟩
  mul a b := ⟨a.d+b.d,fun j => a.atSheet j * b.atSheet (j+a.d)⟩
  inv a := ⟨-a.d,fun j => (a.atSheet (j-a.d))⁻¹⟩
  mul_assoc a b c := by
    apply ext
    · exact add_assoc _ _ _
    · intro j
      change a.atSheet j * b.atSheet (j+a.d) * c.atSheet (j+(a.d+b.d)) =
        a.atSheet j * (b.atSheet (j+a.d) * c.atSheet ((j+a.d)+b.d))
      rw [add_assoc,mul_assoc]
  one_mul a := by
    apply ext
    · exact zero_add _
    · intro j; change 1 * a.atSheet (j+0) = a.atSheet j; simp
  mul_one a := by
    apply ext
    · exact add_zero _
    · exact fun j => mul_one (a.atSheet j)
  inv_mul_cancel a := by
    apply ext
    · exact neg_add_cancel _
    · intro j
      change (a.atSheet (j-a.d))⁻¹ * a.atSheet (j + -a.d) = 1
      rw [sub_eq_add_neg,inv_mul_cancel]

@[simp] theorem d_mul (a b : Run H) : (a*b).d = a.d+b.d := rfl
@[simp] theorem d_inv (a : Run H) : (a⁻¹).d = -a.d := rfl
@[simp] theorem d_one : (1 : Run H).d = 0 := rfl
@[simp] theorem at_mul (a b : Run H) (j : Sheet) :
    (a*b).atSheet j = a.atSheet j * b.atSheet (j+a.d) := rfl
@[simp] theorem at_inv (a : Run H) (j : Sheet) :
    (a⁻¹).atSheet j = (a.atSheet (j-a.d))⁻¹ := rfl
@[simp] theorem at_one (j : Sheet) : (1 : Run H).atSheet j = 1 := rfl
def mer (z : H) : Run H := ⟨1,fun j => if j.val = 4 then z else 1⟩

theorem mer_pow (z : H) (k : ℕ) (hk : k ≤ 5) :
    ((mer z)^k).d = k ∧ ((mer z)^k).atSheet 0 = if k=5 then z else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have hn : k < 5 := by omega
    have hh : ((k:Sheet)).val = k := ZMod.val_natCast_of_lt hn
    rw [pow_succ,d_mul,at_mul,a,b,ite_eq_right (show k≠5 by omega),zero_add]
    simp [mer,hh,show k+1=5 ↔ k=4 by omega]
end Run
end Paper
