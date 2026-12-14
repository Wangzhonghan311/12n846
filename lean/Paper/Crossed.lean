module
public import Paper.BaseChange
@[expose] public section
/-! Crossed homomorphisms are sections into a semidirect product.
A generator assignment extends precisely when it satisfies the Fox rows. -/
set_option maxRecDepth 4500
namespace Paper
open Knot846
noncomputable section
variable {G M : Type} [Group G] [AddCommGroup M] [Module Loc M] {n : ℕ}

structure Affine (ρ : G →* L) (M : Type) where
  pt : G
  vec : M

namespace Affine
variable {ρ : G →* L}
omit [AddCommGroup M] [Module Loc M] in
@[ext] theorem ext {x y : Affine ρ M} (hp : x.pt = y.pt) (hv : x.vec = y.vec) :
    x = y := by cases x; cases y; simp_all

instance : Group (Affine ρ M) where
  one := ⟨1,0⟩
  mul x y := ⟨x.pt*y.pt,x.vec + φ (ρ x.pt) • y.vec⟩
  inv x := ⟨x.pt⁻¹,-(φ (ρ x.pt⁻¹) • x.vec)⟩
  one_mul x := by
    apply ext
    · exact one_mul _
    · change 0 + φ (ρ 1) • x.vec = _; simp
  mul_one x := by
    apply ext
    · exact mul_one _
    · change x.vec + φ (ρ x.pt) • (0:M) = _; simp
  mul_assoc x y z := by
    apply ext
    · exact mul_assoc _ _ _
    · change x.vec + φ (ρ x.pt) • y.vec + φ (ρ (x.pt*y.pt)) • z.vec =
        x.vec + φ (ρ x.pt) • (y.vec + φ (ρ y.pt) • z.vec)
      rw [map_mul,map_mul,mul_smul,smul_add,add_assoc]
  inv_mul_cancel x := by
    apply ext
    · exact inv_mul_cancel _
    · exact neg_add_cancel (φ (ρ x.pt⁻¹) • x.vec)

def fst : Affine ρ M →* G := ⟨⟨fun a => a.pt,rfl⟩,fun _ _ => rfl⟩

theorem derive {z : G} (d : G → M) (h : Crossed ρ z d) : d 1 = 0 := by
  simpa using (h.2 1 1).symm

def sectionOf {z : G} (d : G → M) (h : Crossed ρ z d) : G →* Affine ρ M where
  toFun x := ⟨x,d x⟩
  map_one' := ext rfl (derive d h)
  map_mul' a b := ext rfl (h.2 a b)
end Affine

def column (k : Idx n) : Letter n := .arc k.2 (k.1.val/11) (k.1.val%11)
def assign (v : Idx n → M) (a : Letter n) := ∑ k, toLoc (delta k a) • v k

theorem assign_z (v : Idx n → M) : assign v .meridianPower = 0 := by
  simp [assign,delta]

theorem assign_last (v : Idx n → M) (r : Fin n) (j i : ℕ) (hi : 11 ≤ i) :
    assign v (.arc r j i) = 0 := by
  simp [assign,delta,hit,show ¬ i < 11 by omega]

theorem assign_low (v : Idx n → M) (r : Fin n) (j i : ℕ) (hj : j < 5) (hi : i < 11) :
    assign v (.arc r j i) = v (⟨11*j+i,by omega⟩,r) := by
  let p : I55 := ⟨11*j+i, by omega⟩
  unfold assign
  rw [Finset.sum_eq_single_of_mem (p,r) (Finset.mem_univ _) (by
    intro k _ h
    by_cases e : r = k.2
    · have hne : k.1.val ≠ 11*j+i := fun a => h (Prod.ext (Fin.ext a) e.symm)
      simp [delta,e,hit,Nat.mod_eq_of_lt hj,hne]
    · simp [delta,e])]
  simp [delta,hit,Nat.mod_eq_of_lt hj,p,hi]

theorem assign_col (v : Idx n → M) (k : Idx n) : assign v (column k) = v k := by
  rw [column,assign_low v _ _ _ (by omega) (by omega)]
  congr 1
  exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

def expand (χ : Character n) (v : Idx n → M) (w : List (Letter n)) :=
  ∑ k, toLoc (prefixDerivative χ k w) • v k

theorem expand_cons (χ : Character n) (v : Idx n → M) (a : Letter n) (w : List (Letter n)) :
    expand χ v (a::w) = assign v a + toLoc (weight χ a) • expand χ v w := by
  simp only [expand,prefixDerivative,map_add,map_mul,add_smul,mul_smul,Finset.sum_add_distrib,
    assign,Finset.smul_sum]

def RowOK (χ : Character n) (v : Idx n → M) : Prop :=
  ∀ k, ∑ l, localFox χ k l • v l = 0

theorem row_iff (χ : Character n) (v : Idx n → M) : RowOK χ v ↔
    ∀ r i, expand χ v (wordPair r i).1 = expand χ v (wordPair r i).2 := by
  have h (i : I55) (r : Fin n) :
      ∑ l, localFox χ (i,r) l • v l = expand χ v (wordPair r i).1 -
        expand χ v (wordPair r i).2 := by
    simp only [expand,localFox,deletedFox,RingHom.mapMatrix_apply,Matrix.map_apply,
      Matrix.of_apply,map_sub,sub_smul,Finset.sum_sub_distrib]
  exact ⟨fun a r i => sub_eq_zero.mp ((h i r).symm.trans (a _)),
    fun a k => (h _ _).trans (sub_eq_zero.mpr (a _ _))⟩

variable {P : Exterior} (A : Base P n) (ρ : P.K →* L) (χ : Character n)
def Matches : Prop := ∀ a, GoodLetter a → φ (ρ (A.letter a)) = toLoc (weight χ a)

def graph (v : Idx n → M) (a : Letter n) : Affine ρ M :=
  ⟨A.letter a,assign v a⟩

theorem graph_eval (h : Matches A ρ χ) (v : Idx n → M) (w : List (Letter n))
    (hw : ∀ a ∈ w, GoodLetter a) :
    evalW (graph A ρ v) w = ⟨evalW A.letter w,expand χ v w⟩ := by
  induction w with
  | nil =>
    have hz : expand χ v [] = 0 := by simp [expand,prefixDerivative]
    rw [hz]; rfl
  | cons a w ih =>
    change graph A ρ v a * evalW (graph A ρ v) w = _
    rw [ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)),expand_cons,← h a (hw a List.mem_cons_self)]
    rfl

theorem graph_rel (h : Matches A ρ χ) (v : Idx n → M) :
    Rel (graph A ρ v) ↔ RowOK χ v := by
  rw [row_iff]
  have h1 (r : Fin n) (k : I55) : ∀ a ∈ (wordPair r k).1, GoodLetter a := by
    unfold wordPair; apply side_good; omega
  have h2 (r : Fin n) (k : I55) : ∀ a ∈ (wordPair r k).2, GoodLetter a := by
    unfold wordPair; apply side_good; omega
  unfold Rel
  simp only [graph_eval A ρ χ h v _ (h1 _ _),graph_eval A ρ χ h v _ (h2 _ _),
    A.rel_lift _ _,Affine.mk.injEq,true_and]

theorem from_rows (h : Matches A ρ χ) (v : Idx n → M) (hv : RowOK χ v) :
    ∃ d : P.K → M, Crossed ρ P.z d ∧ ∀ k, d (A.letter (column k)) = v k := by
  obtain ⟨f,fz,fa⟩ := A.extend_cover (graph A ρ v) (by
    intro r j i hj hi
    exact Affine.ext (A.trivial_last r j i hj hi) (assign_last v r j i hi))
    ((graph_rel A ρ χ h v).mpr hv)
  have he : Affine.fst.comp f = MonoidHom.id P.K := by
    apply A.hom_ext
    · rw [MonoidHom.comp_apply,fz]; rfl
    · intro r j i hj; rw [MonoidHom.comp_apply,fa r j i hj]; rfl
  have hp (x : P.K) : (f x).pt = x := DFunLike.congr_fun he x
  refine ⟨fun x => (f x).vec,⟨?_,?_⟩,?_⟩
  · dsimp only; rw [fz]; exact assign_z v
  · intro x y
    dsimp only; rw [map_mul]
    change (f x).vec + φ (ρ (f x).pt) • (f y).vec = _
    simp only [hp]
  · intro k
    dsimp only [column]
    rw [fa _ _ _ (by omega)]
    exact assign_col v k
end
end Paper
