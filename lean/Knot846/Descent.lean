module

public import Knot846.Primitive
public import Knot846.Norm

@[expose] public section

/-! Specialization of a norm identity. Scaling the polynomial before reducing
is essential. So is allowing the leading degree of that polynomial to drop. -/
namespace Knot846
open Polynomial

variable {A E k : Type} [CommRing A] [IsDedekindDomain A]
  [Field E] [Algebra A E] [IsFractionRing A E] [Field k]

omit [IsDedekindDomain A] in
/-- Eliminate a possibly nonintegral constant by cross multiplying coefficients. -/
theorem reduce_proportional (f : A →+* k) (p q : A[X])
    (hp : p.map f ≠ 0) (hq : q.map f ≠ 0)
    (s : E) (he : p.map (algebraMap A E) = C s * q.map (algebraMap A E)) :
    ∃ v : k, v ≠ 0 ∧ p.map f = C v * q.map f := by
  obtain ⟨j,hj⟩ := support_nonempty.mpr hq
  have hj' := mem_support_iff.mp hj
  rw [coeff_map] at hj'
  have row (i : ℕ) : algebraMap A E (p.coeff i) = s * algebraMap A E (q.coeff i) := by
    simpa only [coeff_map, coeff_C_mul] using congrArg (fun r : E[X] => r.coeff i) he
  have cross (i : ℕ) : p.coeff i * q.coeff j = p.coeff j * q.coeff i := by
    apply IsFractionRing.injective A E
    rw [_root_.map_mul,_root_.map_mul,row,row]
    ring
  let v := f (p.coeff j) / f (q.coeff j)
  have hv : p.map f = C v * q.map f := by
    ext i
    rw [coeff_map,coeff_C_mul,coeff_map]
    have h := congrArg f (cross i)
    rw [_root_.map_mul,_root_.map_mul] at h
    dsimp only [v]
    rw [div_mul_eq_mul_div,eq_div_iff hj']
    exact h
  exact ⟨v,fun h => hp (by rw [hv,h]; simp),hv⟩

omit [IsDedekindDomain A] in
theorem reverse_specialize (f : A →+* k) (q : A[X]) :
    q.reverse.map f = (q.map f).reverse * X^(q.natDegree - (q.map f).natDegree) := by
  let m := q.natDegree - (q.map f).natDegree
  have he := reflect_mul (q.map f) 1 (le_refl _) (show (1 : k[X]).natDegree ≤ m by simp)
  rw [mul_one,reflect_one,Nat.add_sub_of_le natDegree_map_le] at he
  rw [reverse,← reflect_map,he]
  rfl

variable [StarRing k] [StarRing E]

omit [IsDedekindDomain A] in
theorem mappedMirror (f : A →+* k) (σ : A →+* A)
    (hf : f.comp σ = (starRingEnd k).comp f) (H : A[X]) :
    (H.map σ).reverse.map f =
      mirror (H.map f) * X^((H.map σ).natDegree - ((H.map σ).map f).natDegree) := by
  rw [reverse_specialize,mirror,Polynomial.map_map,Polynomial.map_map,hf]

theorem norm_specialize (f : A →+* k) (σ : A →+* A)
    (hσ : (algebraMap A E).comp σ = (starRingEnd E).comp (algebraMap A E))
    (hf : f.comp σ = (starRingEnd k).comp f)
    (p : A[X]) (hp : p.map f ≠ 0) (hN : NormAway (p.map (algebraMap A E))) :
    NormAway (p.map f) := by
  obtain ⟨a,b,c,d,w,h,hw,he⟩ := hN
  have pne : p.map (algebraMap A E) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective A E)).mpr
      (fun hz => hp (by rw [hz,Polynomial.map_zero]))
  have hleft : X^a * ((X:E[X])-1)^b * p.map (algebraMap A E) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1:E)))) pne
  have hh : h ≠ 0 := by
    intro hz
    apply hleft
    rw [he,hz,zero_mul,mul_zero]
  obtain ⟨u,H,hu,hH,Hlift⟩ := primitive_scale f h hh
  let P := X^a * (X-1)^b * p
  let Q := X^c * ((X:A[X])-1)^d * (H * (H.map σ).reverse)
  let e := (H.map σ).natDegree - ((H.map σ).map f).natDegree
  have mapP {R : Type} [CommRing R] (g : A →+* R) :
      P.map g = X^a * (X-1)^b * p.map g := by simp [P]
  have mapQ {R : Type} [CommRing R] (g : A →+* R) :
      Q.map g = X^c * (X-1)^d * (H.map g * (H.map σ).reverse.map g) := by
    simp only [Q,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one]
  have hQ : Q.map f = X^(c+e) * (X-1)^d * (H.map f * mirror (H.map f)) := by
    rw [mapQ f,mappedMirror f σ hf,pow_add]
    dsimp only [e]
    ring
  have mne : mirror (H.map f) ≠ 0 := by
    rw [mirror,ne_eq,reverse_eq_zero]
    exact (Polynomial.map_ne_zero_iff (starRingEnd k).injective).mpr hH
  have hX : (X : k[X]) - 1 ≠ 0 := by simpa using X_sub_C_ne_zero (1:k)
  have pne' : P.map f ≠ 0 := by
    rw [mapP]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hX)) hp
  have qne' : Q.map f ≠ 0 := by
    rw [hQ]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hX))
      (mul_ne_zero hH mne)
  have eqM : (H.map σ).reverse.map (algebraMap A E) = C (star u) * mirror h := by
    rw [mappedMirror _ σ hσ,natDegree_map_eq_of_injective (IsFractionRing.injective A E),
      Nat.sub_self,pow_zero,mul_one,Hlift,mirror_mul]
    simp [mirror,starRingEnd_apply]
  have hpr : P.map (algebraMap A E) = C (w / (u * star u)) * Q.map (algebraMap A E) := by
    rw [mapP,he,mapQ,eqM,Hlift]
    have hu' := mul_ne_zero hu (star_ne_zero.mpr hu)
    have aux : C (w / (u * star u)) * (C u * C (star u)) = C w := by
      rw [← C_mul,← C_mul,div_mul_cancel₀ _ hu']
    calc
      _ = (C (w / (u * star u)) * (C u * C (star u))) * X^c * (X-1)^d * (h * mirror h) := by rw [aux]
      _ = _ := by ring
  obtain ⟨v,hv,eq⟩ := reduce_proportional f P Q pne' qne' _ hpr
  refine ⟨a,b,c+e,d,v,H.map f,hv,?_⟩
  rw [← mapP,eq,hQ]
  ring

end Knot846
