module
public import Paper.Laurent
@[expose] public section
/-!
Twisted H1 over the *unlocalized* Laurent ring, using the ordinary right-module
bar resolution. A first-degree generator is [g]. Boundaries are spanned by
[gh]-[g]-ρ(g)[h]. No presentation or diagram enters these definitions.
-/
namespace Paper
open Knot846
noncomputable section
variable {G V : Type} [Group G] [AddCommGroup V] [Module Loc V]

def Crossed (ρ : G →* L) (z : G) (d : G → V) : Prop :=
  d z = 0 ∧ ∀ g h, d (g*h) = d g + φ (ρ g) • d h

namespace Bar
variable {C : Type} [AddCommGroup C] [Module L C] (b : Module.Basis G L C)
variable (ρ : G →* L) (z : G)
def d₁ : C →ₗ[L] L := b.constr L (fun g => ρ g - 1)

@[simp] theorem d₁_gen (g : G) : d₁ b ρ (b g) = ρ g - 1 := by
  rw [d₁,Module.Basis.constr_basis]

abbrev Z := LinearMap.ker (d₁ b ρ)
def d₂ (p : G × G) : Z b ρ :=
  ⟨b (p.1*p.2) - (b p.1 + ρ p.1 • b p.2), by
    apply LinearMap.mem_ker.mpr
    rw [map_sub,map_add,map_smul,d₁_gen,d₁_gen,d₁_gen,map_mul,smul_eq_mul]
    ring⟩

abbrev boundaries := Submodule.span L (Set.range (d₂ b ρ))
abbrev H₁ := Z b ρ ⧸ boundaries b ρ

def adjust : C →ₗ[L] Z b ρ where
  toFun x := ⟨(ρ z - 1) • x - d₁ b ρ x • b z,by
    apply LinearMap.mem_ker.mpr
    rw [map_sub,map_smul,map_smul,d₁_gen,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Submodule.coe_add,map_add,smul_add,add_smul]; abel
  map_smul' a x := by
    apply Subtype.ext
    simp only [RingHom.id_apply,Submodule.coe_smul_of_tower,map_smul,smul_sub,smul_eq_mul,
      mul_smul,smul_comm (ρ z - 1) a]

def classMap : C →ₗ[L] H₁ b ρ := (Submodule.mkQ (M:=Z b ρ) (R:=L) (boundaries b ρ)).comp (adjust b ρ z)
def δ (g : G) : H₁ b ρ := classMap b ρ z (b g)

theorem adjust_cycle (x : Z b ρ) : adjust b ρ z x.val = (ρ z-1) • x := by
  apply Subtype.ext
  change (ρ z-1) • x.val - d₁ b ρ x.val • b z = (ρ z-1) • x.val
  rw [LinearMap.mem_ker.mp x.property,zero_smul,sub_zero]

theorem δ_z : δ b ρ z z = 0 := by
  have h : adjust b ρ z (b z) = 0 := by
    apply Subtype.ext
    change (ρ z-1) • b z - d₁ b ρ (b z) • b z = 0
    rw [d₁_gen,sub_self]
  rw [δ,classMap,LinearMap.comp_apply,h,map_zero]

theorem δ_mul (g h : G) : δ b ρ z (g*h) = δ b ρ z g + ρ g • δ b ρ z h := by
  have he : classMap b ρ z (d₂ b ρ (g,h)).val = 0 := by
    rw [classMap,LinearMap.comp_apply,adjust_cycle,map_smul,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span
        (show d₂ b ρ (g,h) ∈ Set.range (d₂ b ρ) from ⟨(g,h),rfl⟩)),smul_zero]
  change classMap b ρ z (b (g*h) - (b g + ρ g • b h)) = 0 at he
  rw [map_sub,map_add,map_smul,sub_eq_zero] at he
  exact he

-- All other coefficients here are Laurent polynomials.
theorem crossed (f : H₁ b ρ →ₛₗ[φ] V) : Crossed ρ z (fun g => f (δ b ρ z g)) := by
  refine ⟨by dsimp; rw [δ_z,map_zero],fun g h => ?_⟩
  dsimp; rw [δ_mul,map_add,map_smulₛₗ]

theorem hom_ext (hu : IsUnit (φ (ρ z - 1))) (f g : H₁ b ρ →ₛₗ[φ] V)
    (h : ∀ a, f (δ b ρ z a) = g (δ b ρ z a)) : f = g := by
  have he : f.comp (classMap b ρ z) = g.comp (classMap b ρ z) := by
    apply LinearMap.ext_on_range b.span_eq
    exact h
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective (M:=Z b ρ) (R:=L) (boundaries b ρ) x
  have hh := DFunLike.congr_fun he v.val
  rw [LinearMap.comp_apply,LinearMap.comp_apply,classMap,LinearMap.comp_apply,adjust_cycle,
      map_smul,map_smulₛₗ,map_smulₛₗ] at hh
  exact hu.smul_left_cancel.mp hh

def sumMap (d : G → V) : C →ₛₗ[φ] V := by
  letI : Module L V := Module.compHom V φ
  let f := b.constr L d
  exact { toFun := f, map_add' := map_add f, map_smul' := fun r x => map_smul f r x }

omit [Group G] in
theorem sumMap_gen (d : G → V) (g : G) : sumMap b d (b g) = d g := by
  let : Module L V := Module.compHom V φ
  change b.constr L d (b g) = d g
  rw [Module.Basis.constr_basis]

theorem lift (hu : IsUnit (φ (ρ z - 1))) (d : G → V) (hd : Crossed ρ z d) :
    ∃ f : H₁ b ρ →ₛₗ[φ] V, ∀ g, f (δ b ρ z g) = d g := by
  let v := (sumMap b d).comp (Z b ρ).subtype
  have hv : boundaries b ρ ≤ LinearMap.ker v := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,h⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    change sumMap b d (b (g*h) - (b g + ρ g • b h)) = 0
    rw [map_sub,map_add,map_smulₛₗ,sumMap_gen,sumMap_gen,sumMap_gen,hd.2,sub_self]
  let u := hu.unit
  refine ⟨(↑u⁻¹ : Loc) • Submodule.liftQ (M:=Z b ρ) (R:=L) (boundaries b ρ) v hv,fun g => ?_⟩
  change (↑u⁻¹ : Loc) • sumMap b d ((ρ z - 1) • b g - d₁ b ρ (b g) • b z) = d g
  rw [map_sub,map_smulₛₗ,map_smulₛₗ,sumMap_gen,sumMap_gen,hd.1,smul_zero,sub_zero,smul_smul,
    show (↑u⁻¹ : Loc) * φ (ρ z - 1) = 1 from Units.inv_mul u,one_smul]
end Bar
end
end Paper
