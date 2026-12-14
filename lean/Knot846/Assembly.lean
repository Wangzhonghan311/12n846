module

public import Knot846.Homology

@[expose] public section

/-! Concrete character evaluation on the generators. The final obstruction
uses the original PD ordering, with no pivot ordering in the statement. -/
namespace Knot846
open Matrix Polynomial

/-- Class of s_(j,i), including the omitted meridian. -/
noncomputable def generatorAt (j i : ℕ) : Presented :=
  if h : j*11+i < 55 ∧ i < 11 then generator ⟨j*11+i,h.1⟩ else 0

theorem coord_at (j i : ℕ) (hj : j < 5) (hi : i < 12) :
    coord (generatorAt j i) =
    ((210:F)^j * U[i]?.getD 0, (464:F)^j * V[i]?.getD 0) := by
  by_cases h : i < 11
  · rw [generatorAt,dite_eq_left (show j*11+i < 55 ∧ i < 11 by omega),coord_gen,levels]
    dsimp only
    rw [show (j*11+i)/11=j by omega, show (j*11+i)%11=i by omega]
  · have e : i = 11 := by omega
    rw [generatorAt,dite_eq_right (by omega),map_zero,e,
      show U[11]?.getD 0 = (0:F) by decide, show V[11]?.getD 0 = (0:F) by decide,
      mul_zero,mul_zero]
    rfl

variable {n : ℕ}
abbrev Character (n : ℕ) := GroupN n →+ F

/-- The factor is defined by evaluating the actual homomorphism on
one summand. No basis vector or claimed root enters this definition. -/
noncomputable def charMatrix (χ : Character n) (r : Fin n) : Sq E[X] 55 :=
  diagramMatrix (fun j i => C (ξ ^ (χ (Pi.single r (generatorAt j i))).val)) X

noncomputable def twistProduct (χ : Character n) : E[X] :=
  ∏ r, (charMatrix χ r).det

theorem matrix_congr {R : Type} [CommRing R] (p q : ℕ → ℕ → R) (t : R)
    (h : ∀ j i, j < 5 → i < 12 → p j i = q j i) :
    diagramMatrix p t = diagramMatrix q t := by
  have hsmall : ∀ k : Fin 11,
      let a := relators[k.val]?.getD (0,0,0)
      a.1 < 12 ∧ a.2.2 < 12 := by decide +kernel
  ext r k
  have hb := hsmall ⟨r.val%11, Nat.mod_lt _ (by decide)⟩
  have hj : r.val/11 < 5 := by omega
  dsimp only [diagramMatrix,Matrix.of_apply]
  rw [h _ _ hj hb.1,h _ _ hj hb.2]

theorem charMatrix_eq (z : Space n) (r : Fin n) :
    charMatrix (character z) r =
    diagramMatrix (fun j i => C (ξ ^ (z.1 r * 210^j * U[i]?.getD 0 +
      z.2 r * 464^j * V[i]?.getD 0).val)) X := by
  apply matrix_congr
  intro j i hj hi
  rw [character_single,coord_at j i hj hi]
  simp only [mul_assoc]

theorem permutation_unit :
    ∃ u : E, u ≠ 0 ∧ ∀ A : Sq E[X] 55, (A.submatrix row col).det = C u * A.det := by
  let r := Equiv.ofBijective row row_bijective
  let c := Equiv.ofBijective col col_bijective
  let sr := (Equiv.Perm.sign r : ℤ)
  let sc := (Equiv.Perm.sign c : ℤ)
  have hr : IsUnit (sr : E[X]) := (Equiv.Perm.sign r).isUnit.map (Int.castRingHom E[X])
  have hc : IsUnit (sc : E[X]) := (Equiv.Perm.sign c).isUnit.map (Int.castRingHom E[X])
  obtain ⟨u,hu,he⟩ := Polynomial.isUnit_iff.mp (hr.mul hc)
  refine ⟨u,hu.ne_zero,fun A => ?_⟩
  have h : A.submatrix row col = (A.submatrix id c).submatrix r id := by rfl
  rw [h,det_permute,det_permute',he,mul_assoc]

theorem relation_products (z : Space n) :
    ∃ u : E, u ≠ 0 ∧ productPoly ξ z = C u * twistProduct (character z) := by
  obtain ⟨u,hu,he⟩ := permutation_unit
  have h (r : Fin n) : charPoly ξ (z.1 r) (z.2 r) = C u * (charMatrix (character z) r).det := by
    rw [charPoly, block_eq, he, charMatrix_eq]
  refine ⟨u^n,pow_ne_zero _ hu,?_⟩
  simp only [productPoly,h,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,C_pow,twistProduct]

theorem norm_scalar (u : E) (hu : u ≠ 0) {p : E[X]} (h : NormAway p) :
    NormAway (C u * p) := by
  obtain ⟨a,b,c,d,w,g,hw,he⟩ := h
  refine ⟨a,b,c,d,u*w,g,mul_ne_zero hu hw,?_⟩
  rw [C_mul]
  calc
    _ = C u * (X^a * (X-1)^b * p) := by ring
    _ = _ := by rw [he]; ring

/-- This implication has only the standard foundational axioms. -/
theorem presentation_of_arithmetic (ha : Arithmetic) (hn : 0 < n)
    (B : Linking) (hb : GoodForm B) (M : AddSubgroup (GroupN n))
    (hs : Stable M) (hm : Metabolic B M) :
    ∃ χ : Character n, (∀ x ∈ M, χ x = 0) ∧
      twistProduct χ ≠ 0 ∧ ¬ NormAway (twistProduct χ) := by
  obtain ⟨h1,h2,h3⟩ := transport_good hb
  obtain ⟨z,hz,hne,hbad⟩ := metabolizer_obstruction_of_arithmetic ha hn
    (transported B) h1 h2 h3 (transferred M) (transferred_stable M hs)
    (transferred_metabolic B M hm)
  obtain ⟨u,hu,he⟩ := relation_products z
  rw [he] at hne hbad
  exact ⟨character z,annihilates M hz, right_ne_zero_of_mul hne, fun h => hbad (norm_scalar u hu h)⟩
end Knot846
