module

public import Knot846.Assembly

@[expose] public section

/-! Two positive words encode the lifted crossing relation.
At the wrap they are W₄ z X₀ and Y₄ z W₀ after cancellation of the
common final inverse of z. This permits a direct prefix-sum Fox derivative. -/
namespace Knot846
open Polynomial Matrix
variable {n : ℕ}

inductive Letter (n : ℕ) where
  | meridianPower
  | arc (r : Fin n) (level label : ℕ)

def side (r : Fin n) (j u v : ℕ) : List (Letter n) :=
  .arc r j u :: ((if j = 4 then [.meridianPower] else []) ++ [.arc r ((j+1)%5) v])

def wordPair (r : Fin n) (i : I55) : List (Letter n) × List (Letter n) :=
  let j := i.val / 11
  let (w,x,y) := relators[i.val%11]?.getD (0,0,0)
  (side r j w x,side r j y w)

noncomputable def weight (χ : Character n) : Letter n → E[X]
  | .meridianPower => X
  | .arc r j i => C (ξ ^ (χ (Pi.single r (generatorAt j i))).val)

noncomputable def delta (k : I55 × Fin n) : Letter n → E[X]
  | .meridianPower => 0
  | .arc r j i => if r = k.2 then hit j i k.1.val 1 else 0

noncomputable def prefixDerivative (χ : Character n) (k : I55 × Fin n) :
    List (Letter n) → E[X]
  | [] => 0
  | a :: w => delta k a + weight χ a * prefixDerivative χ k w

noncomputable def deletedFox (χ : Character n) :
    Matrix (I55 × Fin n) (I55 × Fin n) E[X] :=
  .of fun i k =>
    let (l,r) := wordPair i.2 i.1
    prefixDerivative χ k l - prefixDerivative χ k r

theorem mul_hit (a : E[X]) (j i k : ℕ) : a * hit j i k (1:E[X]) = hit j i k a := by
  unfold hit
  split <;> simp

theorem side_formula (χ : Character n) (r : Fin n) (j u v : ℕ) (k : I55) :
    prefixDerivative χ (k,r) (side r j u v) = hit j u k.val 1 +
      hit (j+1) v k.val ((if j = 4 then X else 1) *
        C (ξ ^ (χ (Pi.single r (generatorAt j u))).val)) := by
  by_cases hj : j = 4
  · simp only [side,hj,ite_true,List.cons_append,List.nil_append,prefixDerivative,
      delta,weight,mul_zero,add_zero,zero_add,← mul_assoc, X_mul_C]
    rw [mul_hit]; rfl
  · simp only [side,ite_eq_right hj,List.nil_append,prefixDerivative,delta,weight,
      ite_true,mul_zero,add_zero,one_mul,mul_hit]
    simp only [hit,Nat.mod_mod]

theorem side_other (χ : Character n) {r s : Fin n} (h : r ≠ s) (j u v : ℕ) (k : I55) :
    prefixDerivative χ (k,s) (side r j u v) = 0 := by
  by_cases hj : j = 4 <;> simp [side,hj,prefixDerivative,delta,h]

theorem deleted_blocks (χ : Character n) :
    deletedFox χ = blockDiagonal (charMatrix χ) := by
  apply Matrix.ext
  rintro ⟨i,r⟩ ⟨k,s⟩
  by_cases he : r = s
  · subst s
    rw [blockDiagonal_apply_eq]
    simp only [deletedFox,Matrix.of_apply,wordPair,side_formula,charMatrix,diagramMatrix]
    ring
  · rw [blockDiagonal_apply_ne _ _ _ he]
    simp only [deletedFox,Matrix.of_apply,wordPair,side_other χ he,sub_zero]

theorem deleted_det (χ : Character n) : (deletedFox χ).det = twistProduct χ := by
  rw [deleted_blocks,det_blockDiagonal]
  rfl

/-- Independent check that every crossing, including the omitted one,
has equal classes on its two lifted sides. -/
def layerValue (j i : ℕ) : F × F :=
  (210^j * U[i]?.getD 0,464^j * V[i]?.getD 0)

set_option maxRecDepth 5000 in
theorem all_lifted :
    ∀ j : Fin 5, ∀ k : Fin 12,
      let (w,x,y) := relators[k.val]?.getD (0,0,0)
      w < 12 ∧ x < 12 ∧ y < 12 ∧
      layerValue j w + layerValue ((j.val+1)%5) x =
      layerValue j y + layerValue ((j.val+1)%5) w := by decide +kernel

theorem abelianized (j : Fin 5) (k : Fin 12) :
    let (w,x,y) := relators[k.val]?.getD (0,0,0)
    generatorAt j w + generatorAt ((j.val+1)%5) x =
    generatorAt j y + generatorAt ((j.val+1)%5) w := by
  have hh := all_lifted j k
  dsimp only at hh ⊢
  obtain ⟨hw,hx,hy,hrel⟩ := hh
  apply coord.injective
  have hnext : (j.val+1)%5 < 5 := Nat.mod_lt _ (by decide)
  rw [map_add,map_add,coord_at _ _ j.isLt hw,coord_at _ _ hnext hx,
    coord_at _ _ j.isLt hy,coord_at _ _ hnext hw]
  exact hrel

theorem powers_add (a b : F) : ξ^(a+b).val = ξ^a.val * ξ^b.val := by
  rw [ZMod.val_add,← pow_add]
  have h := pow_mod_orderOf ξ (a.val + b.val)
  rw [← ξ_primitive.eq_orderOf] at h
  exact h

theorem side_weight (χ : Character n) (r : Fin n) (j u v : ℕ) :
    ((side r j u v).map (weight χ)).prod =
    (if j = 4 then X else 1) *
      C (ξ ^ (χ (Pi.single r (generatorAt j u + generatorAt ((j+1)%5) v))).val) := by
  rw [Pi.single_add,map_add,powers_add,C_mul]
  by_cases hj : j = 4
  · simp [side,weight,hj]
    ring
  · simp [side,weight,hj]

theorem words_agree (χ : Character n) (r : Fin n) (i : I55) :
    ((wordPair r i).1.map (weight χ)).prod =
    ((wordPair r i).2.map (weight χ)).prod := by
  have h := abelianized ⟨i.val/11,by omega⟩ ⟨i.val%11,by omega⟩
  dsimp only at h
  simp only [wordPair,side_weight,h]
end Knot846
