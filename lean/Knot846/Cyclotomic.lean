module

public import Knot846.Descent
public import Knot846.Obstruction
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal

@[expose] public section

/-! Return to the characteristic-zero polynomial. -/
namespace Knot846
open Polynomial NumberField

theorem root_primitive : IsPrimitiveRoot root 701 := by
  have he : orderOf root = 701 := orderOf_eq_prime units.1 units.2.1
  exact he ▸ IsPrimitiveRoot.orderOf root

/-- The same matrix formula, now with indeterminate t and a supplied qth
root in an arbitrary coefficient ring. -/
noncomputable def charPoly {R : Type} [CommRing R] (ζ : R) (a b : F) : R[X] :=
  (block (fun j i => C (ζ ^ (a * 210^j * U[i]?.getD 0 + b * 464^j * V[i]?.getD 0).val))
    (X : R[X])).det

noncomputable def productPoly {R : Type} [CommRing R] (ζ : R) {n : ℕ} (z : Space n) : R[X] :=
  ∏ i, charPoly ζ (z.1 i) (z.2 i)

theorem charPoly_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (ζ : R) (a b : F) :
    (charPoly ζ a b).map f = charPoly (f ζ) a b := by
  rw [← coe_mapRingHom, charPoly, RingHom.map_det,block_map]
  simp only [coe_mapRingHom,map_C,_root_.map_pow,map_X,charPoly]

theorem productPoly_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (ζ : R) {n : ℕ} (z : Space n) :
    (productPoly ζ z).map f = productPoly (f ζ) z := by
  simp only [productPoly,Polynomial.map_prod,charPoly_map]

theorem productPoly_root {n : ℕ} (z : Space n) :
    productPoly root z = determinantProduct z := by rfl

section
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  [IsCyclotomicExtension {701} ℚ E] {ζ : E}

/-- Construct the reduction of the entire ring of integers from the
integral power basis. The commuting square is proved on its generator. -/
theorem specialization (hz : IsPrimitiveRoot ζ 701) (hs : star ζ * ζ = 1) :
    ∃ f : 𝓞 E →+* K, f hz.toInteger = root ∧
      f.comp (RingOfIntegers.mapRingHom (starRingEnd E)) = (starRingEnd K).comp f := by
  let B := hz.integralPowerBasis
  have hg : (algebraMap (𝓞 E) E) B.gen = ζ := by
    rw [show B.gen = hz.toInteger from hz.integralPowerBasis_gen]
    exact hz.coe_toInteger
  have hm : minpoly ℤ B.gen = cyclotomic 701 ℤ := by
    rw [← minpoly.algebraMap_eq (A := ℤ) (RingOfIntegers.coe_injective (K:=E)) B.gen,
      hg,cyclotomic_eq_minpoly hz (by decide)]
  have hmin : aeval root (minpoly ℤ B.gen) = 0 := by
    rw [hm,aeval_def,← eval_map,RingHom.ext_int (algebraMap ℤ K) (Int.castRingHom K),
      map_cyclotomic_int]
    exact root_primitive.isRoot_cyclotomic (by decide)
  let f := (B.lift root hmin).toRingHom
  have hgen : f B.gen = root := B.lift_gen root hmin
  have hu : f hz.toInteger = root := by rw [← hz.integralPowerBasis_gen]; exact hgen
  refine ⟨f,hu,?_⟩
  let σ := RingOfIntegers.mapRingHom (starRingEnd E)
  have hb : σ B.gen * B.gen = 1 := by
    apply RingOfIntegers.coe_injective
    rw [_root_.map_mul,_root_.map_one]
    change star ((algebraMap (𝓞 E) E) B.gen) * (algebraMap (𝓞 E) E) B.gen = 1
    rwa [hg]
  have hf : f (σ B.gen) * root = 1 := by
    rw [← hgen,← _root_.map_mul,hb,_root_.map_one]
  have hc : f (σ B.gen) = star root :=
    mul_right_cancel₀ (root_primitive.ne_zero (by decide)) (hf.trans units.2.2.1.symm)
  have hcomp : (f.comp σ).toIntAlgHom = ((starRingEnd K).comp f).toIntAlgHom := by
    apply B.algHom_ext
    rw [RingHom.toIntAlgHom_apply,RingHom.toIntAlgHom_apply,RingHom.comp_apply,
      RingHom.comp_apply,hgen,starRingEnd_apply,hc]
  exact RingHom.ext (fun x => DFunLike.congr_fun hcomp x)

theorem obstruction_charZero_of_arithmetic (ha : Arithmetic)
    (hz : IsPrimitiveRoot ζ 701) (hs : star ζ * ζ = 1)
    {n : ℕ} (hn : 0 < n) (L : Submodule F (Space n)) (hi : Invariant L) (hl : SelfDual L) :
    ∃ z ∈ L, productPoly ζ z ≠ 0 ∧ ¬NormAway (productPoly ζ z) := by
  obtain ⟨f,hf,hcomm⟩ := specialization hz hs
  obtain ⟨z,hzL,hne,hnorm⟩ := obstruction_of_arithmetic ha hn L hi hl
  let p := productPoly hz.toInteger z
  have hm : p.map f = determinantProduct z := by
    rw [show p = productPoly hz.toInteger z from rfl,productPoly_map,hf,productPoly_root]
  have hp : p.map f ≠ 0 := hm.symm ▸ hne
  have he : p.map (algebraMap (𝓞 E) E) = productPoly ζ z := by
    rw [show p = productPoly hz.toInteger z from rfl,productPoly_map]
    rfl
  refine ⟨z,hzL,?_⟩
  rw [← he]
  constructor
  · apply (Polynomial.map_ne_zero_iff RingOfIntegers.coe_injective).mpr
    intro heq
    exact hp (by rw [heq,Polynomial.map_zero])
  · intro hn'
    apply hnorm
    rw [← hm]
    exact norm_specialize f _ rfl hcomm p hp hn'
end

end Knot846
