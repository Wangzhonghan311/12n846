module
public import Paper.Bar
@[expose] public section
/-! Change of scalars for the cokernel of a square presentation, proved
using the universal property, without a flatness assumption. -/
namespace Paper
open Knot846 Matrix
noncomputable section
variable {R S V I : Type} [CommRing R] [CommRing S] [AddCommGroup V] [Module S V]
    [Fintype I] [DecidableEq I]

def colClass (A : Matrix I I R) (i : I) : Coker A := proj A (Pi.single i 1)

theorem combine (A : Matrix I I R) (x : I → R) :
    proj A x = ∑ i, x i • colClass A i := by
  conv_lhs => rw [← sum_expansion x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [colClass,← map_smul]
  congr 1
  ext j; simp [Pi.single_apply]

theorem row_zero (A : Matrix I I R) (i : I) :
    ∑ j, A i j • colClass A j = 0 := by
  change ∑ j, A.row i j • colClass A j = 0
  rw [← combine]
  exact (proj_zero _ _).mpr ⟨Pi.single i 1, by rw [single_vecMul,one_smul]⟩

theorem cok_ext (A : Matrix I I R) {ψ : R →+* S} (f g : Coker A →ₛₗ[ψ] V)
    (h : ∀ i, f (colClass A i) = g (colClass A i)) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range A.vecMulLinear) x
  change f (proj A v) = g (proj A v)
  rw [combine,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ,map_smulₛₗ,h]

def rowMap (ψ : R →+* S) (v : I → V) : (I → R) →ₛₗ[ψ] V where
  toFun x := ∑ i, ψ (x i) • v i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_smul,Finset.smul_sum]

theorem cok_lift (A : Matrix I I R) (ψ : R →+* S) (v : I → V)
    (h : ∀ i, ∑ j, ψ (A i j) • v j = 0) :
    ∃ f : Coker A →ₛₗ[ψ] V, ∀ j, f (colClass A j) = v j := by
  have hm : LinearMap.range A.vecMulLinear ≤ LinearMap.ker (rowMap ψ v) := by
    rw [range_vecMulLinear]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  refine ⟨Submodule.liftQ _ _ hm,fun j => ?_⟩
  change ∑ i, ψ ((Pi.single j 1 : I → R) i) • v i = v j
  simp [Pi.single_apply,apply_ite ψ,ite_smul]

variable (A : Matrix I I L)

theorem push_exists :
    ∃ f : Coker A →ₛₗ[φ] Coker (φ.mapMatrix A),
      ∀ j, f (colClass A j) = colClass (φ.mapMatrix A) j :=
  cok_lift A φ _ (row_zero (φ.mapMatrix A))

def push := (push_exists A).choose
theorem push_apply (i : I) : push A (colClass A i) = colClass (φ.mapMatrix A) i :=
  (push_exists A).choose_spec i

variable {N : Type} [AddCommGroup N] [Module Loc N]

theorem push_lift (f : Coker A →ₛₗ[φ] N) :
    ∃ g : Coker (φ.mapMatrix A) →ₗ[Loc] N, g.comp (push A) = f := by
  have h (i : I) : ∑ j, φ (A i j) • f (colClass A j) = 0 := by
    have hh := congrArg f (row_zero A i)
    simpa only [map_sum,map_smulₛₗ,map_zero] using hh
  obtain ⟨g,hg⟩ := cok_lift (φ.mapMatrix A) (RingHom.id Loc)
    (fun i => f (colClass A i)) h
  exact ⟨g,cok_ext A _ _ fun i => by rw [LinearMap.comp_apply,push_apply,hg]⟩

theorem push_ext (f g : Coker (φ.mapMatrix A) →ₗ[Loc] N)
    (h : f.comp (push A) = g.comp (push A)) : f = g := by
  apply cok_ext
  intro i
  simpa only [LinearMap.comp_apply,push_apply] using DFunLike.congr_fun h (colClass A i)

variable {G : Type} [Group G] {ρ : G →* L} {z : G}

structure Universal (ρ : G →* L) (z : G) (M : Type) [AddCommGroup M] [Module Loc M] where
  d : G → M
  law : Crossed ρ z d
  lift : ∀ (V : Type) [AddCommGroup V] [Module Loc V] (f : G → V), Crossed ρ z f →
    ∃ F : M →ₗ[Loc] V, ∀ x, F (d x) = f x
  ext : ∀ (V : Type) [AddCommGroup V] [Module Loc V] (f g : M →ₗ[Loc] V),
    (∀ x, f (d x) = g (d x)) → f = g

def Universal.equiv {M : Type} [AddCommGroup M] [Module Loc M]
    (a : Universal ρ z M) (b : Universal ρ z N) : M ≃ₗ[Loc] N := by
  let f := (a.lift N b.d b.law).choose
  let g := (b.lift M a.d a.law).choose
  have hf : ∀ x, f (a.d x) = b.d x := (a.lift N b.d b.law).choose_spec
  have hg : ∀ x, g (b.d x) = a.d x := (b.lift M a.d a.law).choose_spec
  exact LinearEquiv.ofLinearMap f g
    (b.ext _ _ _ fun x => by simp only [LinearMap.comp_apply,hg,hf,LinearMap.id_apply])
    (a.ext _ _ _ fun x => by simp only [LinearMap.comp_apply,hf,hg,LinearMap.id_apply])

variable {C : Type} [AddCommGroup C] [Module L C] {b : Module.Basis G L C}

def fromBar (e : Bar.H₁ b ρ ≃ₗ[L] Coker A) (hu : IsUnit (φ (ρ z - 1))) :
    Universal ρ z (Coker (φ.mapMatrix A)) where
  d x := push A (e (Bar.δ b ρ z x))
  law := Bar.crossed b ρ z ((push A).comp e.toLinearMap)
  lift V _ _ f hf := by
    obtain ⟨g,hg⟩ := Bar.lift b ρ z hu f hf
    obtain ⟨l,hl⟩ := push_lift A (g.comp e.symm.toLinearMap)
    refine ⟨l,fun x => ?_⟩
    have h := DFunLike.congr_fun hl (e (Bar.δ b ρ z x))
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,e.symm_apply_apply,hg] using h
  ext V _ _ f g h := by
    apply push_ext
    have hh : (f.comp (push A)).comp e.toLinearMap = (g.comp (push A)).comp e.toLinearMap :=
      Bar.hom_ext b ρ z hu _ _ h
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact DFunLike.congr_fun hh x
end
end Paper
