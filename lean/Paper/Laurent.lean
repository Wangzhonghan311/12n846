module
public import Paper.Pairing
public import Mathlib.Algebra.Polynomial.Laurent
@[expose] public section
namespace Paper
open Knot846 Polynomial
noncomputable section
abbrev L := LaurentPolynomial E
def t : L := LaurentPolynomial.T 1
def starL : L →+* L :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (starRingEnd E))
    (LaurentPolynomial.isUnit_T (-1)).unit

theorem unitX : IsUnit (toLoc X) := IsLocalization.Away.isUnit_of_dvd denom (dvd_mul_right _ _)
def φ : L →+* Loc := LaurentPolynomial.eval₂ (toLoc.comp C) unitX.unit

theorem toL_eval (p : E[X]) :
    eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) p = toLaurent p := by
  have h : eval₂RingHom (LaurentPolynomial.C : E →+* L) (LaurentPolynomial.T 1) =
      toLaurent := by
    ext <;> simp
  exact DFunLike.congr_fun h p

theorem φ_poly (p : E[X]) : φ (toLaurent p) = toLoc p := by
  have h : φ.comp toLaurent = toLoc := by
    ext <;> simp [φ,LaurentPolynomial.eval₂_T,LaurentPolynomial.eval₂_C,IsUnit.unit_spec]
  exact DFunLike.congr_fun h p

theorem φ_t : φ t = toLoc X := by rw [t,← toLaurent_X,φ_poly]
theorem φ_step : IsUnit (φ (t-1)) := by
  rw [map_sub,φ_t,map_one,← map_one toLoc,← map_sub]
  exact step_unit

theorem star_poly (p : E[X]) :
    Associated (starL (toLaurent p)) (toLaurent (mirror p)) := by
  have h := eval₂_reverse_mul_pow LaurentPolynomial.C (LaurentPolynomial.T (-1) : L)
    (p.map (starRingEnd E))
  rw [LaurentPolynomial.invOf_T,neg_neg,toL_eval,eval₂_map] at h
  rw [starL,LaurentPolynomial.eval₂_toLaurent,IsUnit.unit_spec,← h]
  exact associated_mul_unit_left _ _ ((LaurentPolynomial.isUnit_T _).pow _)

def KLNorm (δ : ℕ) (p : L) : Prop :=
  ∃ (c : E) (k : ℤ) (h : L), c ≠ 0 ∧
    p = (LaurentPolynomial.C c * LaurentPolynomial.T k * (t-1)^δ) * (h * starL h)

theorem reduce_KL {δ : ℕ} {p : L} (h : KLNorm δ p) : LocalNorm (φ p) := by
  obtain ⟨c,k,g,hc,rfl⟩ := h
  have hunit : IsUnit (φ (LaurentPolynomial.C c * LaurentPolynomial.T k * (t-1)^δ)) := by
    rw [map_mul,map_pow]
    exact ((((isUnit_iff_ne_zero.mpr hc).map LaurentPolynomial.C).mul
      (LaurentPolynomial.isUnit_T k)).map φ).mul (φ_step.pow δ)
  obtain ⟨m,f,hf⟩ := LaurentPolynomial.exists_T_pow g
  have he : Associated (toLaurent f) g := hf ▸ associated_mul_unit_left g _ (LaurentPolynomial.isUnit_T m)
  have hm : Associated (toLaurent (mirror f)) (starL g) :=
    (star_poly f).symm.trans (he.map starL)
  refine ⟨f,?_⟩
  rw [← φ_poly,map_mul φ _ (g * starL g)]
  apply Associated.trans _ (associated_unit_mul_right _ _ hunit)
  rw [map_mul toLaurent]
  exact (he.mul_mul hm).map φ

def twist (D : Data) (χ : D.fill.H →+ F) : D.ext.K →* L where
  toFun g := LaurentPolynomial.C (ξ ^ (χ (D.fill.q g)).val) * LaurentPolynomial.T (D.ext.degree g)
  map_one' := by
    have ho : D.ext.degree 1 = 0 := by simp [Exterior.degree]
    simp [q_one,ho,LaurentPolynomial.T_zero]
  map_mul' x y := by
    rw [D.fill.mul,map_add,powers_add,map_mul,Exterior.degree_mul,LaurentPolynomial.T_add]
    ring

theorem twist_z (D : Data) (χ : D.fill.H →+ F) : twist D χ D.ext.z = t := by
  simp [twist,D.fill.kill,t]

theorem twist_s (D : Data) (χ : D.fill.H →+ F) (j : ℕ) (g : D.ext.G) (hg : D.ext.len g = 1) :
    twist D χ (D.ext.s j g hg) =
      LaurentPolynomial.C (ξ ^ (χ (D.fill.q (D.ext.s j g hg))).val) := by
  simp [twist,LaurentPolynomial.T_zero]
end
end Paper
