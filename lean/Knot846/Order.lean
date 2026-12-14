module
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
@[expose] public section

/-!
The determinant ideal of a square presentation is intrinsic. Lifting an
isomorphism in both directions gives one block factorization per divisibility.
The two presentations may have different numbers of generators.
-/
namespace Knot846
open Matrix
variable {R I J : Type} [CommRing R] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
abbrev Coker (A : Matrix I I R) := (I → R) ⧸ LinearMap.range A.vecMulLinear
noncomputable def proj (A : Matrix I I R) : (I → R) →ₗ[R] Coker A :=
  (LinearMap.range A.vecMulLinear).mkQ

omit [DecidableEq I] in
theorem proj_zero (A : Matrix I I R) (v : I → R) :
    proj A v = 0 ↔ ∃ w, w ᵥ* A = v :=
  Submodule.Quotient.mk_eq_zero _

omit [DecidableEq J] in
theorem lift_rows (A : Matrix I I R) (B : Matrix J J R) (f : Coker A ≃ₗ[R] Coker B) :
    ∃ C : Matrix I J R, ∀ v, proj B (v ᵥ* C) = f (proj A v) := by
  choose w hw using fun i : I =>
    Submodule.Quotient.mk_surjective (LinearMap.range B.vecMulLinear)
      (f (proj A (Pi.single i 1)))
  let C : Matrix I J R := .of w
  have h : (proj B).comp C.vecMulLinear = f.toLinearMap.comp (proj A) := by
    apply LinearMap.pi_ext
    intro i x
    have hs : Pi.single i x = x • (Pi.single i (1:R)) := by
      ext j
      simp [Pi.single_apply]
    have hi : proj B (C.row i) = f (proj A (Pi.single i 1)) := hw i
    simp only [LinearMap.comp_apply,vecMulLinear_apply,single_vecMul,map_smul,hi]
    rw [hs,map_smul,map_smul]
    rfl
  exact ⟨C, fun v => DFunLike.congr_fun h v⟩

omit [DecidableEq I] [Fintype I] [DecidableEq J] in
theorem factor_rows (L : Matrix I J R) (B : Matrix J J R)
    (h : ∀ i, proj B (L.row i) = 0) : ∃ U : Matrix I J R, U * B = L := by
  choose w hw using fun i => (proj_zero B _).mp (h i)
  refine ⟨.of w, ?_⟩
  exact Matrix.ext fun i j => congrFun (hw i) j

theorem det_dvd (A : Matrix I I R) (B : Matrix J J R)
    (e : Coker A ≃ₗ[R] Coker B) : B.det ∣ A.det := by
  obtain ⟨C,hC⟩ := lift_rows A B e
  obtain ⟨D,hD⟩ := lift_rows B A e.symm
  obtain ⟨U,hU⟩ := factor_rows (A*C) B (by
    intro i
    change proj B (A.row i ᵥ* C) = 0
    have hi := (proj_zero A (A.row i)).mpr
      ⟨Pi.single i 1,by rw [single_vecMul,one_smul]⟩
    rw [hC,hi,map_zero])
  obtain ⟨V,hV⟩ := factor_rows (1-D*C) B (by
    intro i
    change proj B ((1 : Matrix J J R).row i - (D.row i ᵥ* C)) = 0
    have hi := hD ((1 : Matrix J J R).row i)
    have hh : (1 : Matrix J J R).row i ᵥ* D = D.row i := by
      change ((1 : Matrix J J R) * D).row i = D.row i
      rw [Matrix.one_mul]
    rw [hh] at hi
    rw [map_sub,hC,hi,e.apply_symm_apply,sub_self])
  have hblock : fromBlocks A U (-D) V * fromBlocks 1 (-C) 0 B =
      fromBlocks A 0 (-D) 1 := by
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero,add_zero,Matrix.mul_neg,Matrix.neg_mul,
      neg_neg,hU,hV,neg_add_cancel,add_sub_cancel]
  have h := congrArg Matrix.det hblock
  rw [det_mul,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,det_one,det_one,one_mul,mul_one] at h
  exact ⟨_,h.symm.trans (mul_comm _ _)⟩

theorem order_intrinsic {A : Matrix I I R} {B : Matrix J J R}
    (e : Coker A ≃ₗ[R] Coker B) : A.det ∣ B.det ∧ B.det ∣ A.det :=
  ⟨det_dvd B A e.symm,det_dvd A B e⟩
end Knot846
