module
public import Paper.Assembly
@[expose] public section
namespace Paper
open Knot846
noncomputable section

def tau : Presented →+ Presented :=
  AddMonoidHom.mk' shift (by
    intro x y
    apply coord.injective
    simp [shift,eigenStep,mul_add])

def diag (n : ℕ) : GroupN n →+ GroupN n :=
  AddMonoidHom.mk' (fun x i => tau (x i)) (by intro x y; ext i; simp)

theorem diag_single {n : ℕ} (r : Fin n) (x : Presented) :
    diag n (Pi.single r x) = Pi.single r (shift x) := by
  funext i
  change tau ((Pi.single r x : GroupN n) i) = _
  by_cases hi : i = r
  · subst i; simp; rfl
  · simp [Pi.single_eq_of_ne hi]

theorem exponent (x : Presented) : (701:ℕ) • x = 0 := by
  apply coord.injective
  rw [map_nsmul,map_zero]
  apply Prod.ext <;> simp [nsmul_eq_mul,show (701:F) = 0 by decide]

abbrev enc : F →+ UnitAddCircle := ZMod.toAddCircle

theorem encode_link (L : Presented →+ Presented →+ UnitAddCircle) :
    ∃ B : Linking, ∀ x y, enc (B x y) = L x y := by
  have he (x y : Presented) : ∃ a : F, enc a = L x y := by
    have hu : (701:ℕ) • (L x y) = 0 := by rw [← map_nsmul,exponent,map_zero]
    obtain ⟨m,_,hm⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 701)).mp hu
    exact ⟨m,by simpa only [enc,ZMod.toAddCircle_natCast,mul_one] using hm⟩
  choose b hb using he
  have h (x a c : Presented) : b x (a+c) = b x a + b x c := by
    apply ZMod.toAddCircle_injective
    change enc _ = enc _
    rw [map_add,hb,hb,hb,map_add]
  refine ⟨AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (b x) (h x)) ?_,hb⟩
  intro x y
  apply AddMonoidHom.ext; intro z
  apply ZMod.toAddCircle_injective
  change enc (b (x+y) z) = enc (b x z + b y z)
  rw [map_add,hb,hb,hb,map_add,AddMonoidHom.add_apply]

def Admissible (V : Data) (N : AddSubgroup V.fill.H) : Prop :=
  (∀ x ∈ N, V.deck x ∈ N) ∧ (∀ x, x ∈ N ↔ ∀ y ∈ N, V.link x y = 0)

variable {U V : Data} {n : ℕ}
namespace Gluing
variable (J : Gluing U V n) (W : Wirtinger U.ext cross 11)

theorem intertwine (x : GroupN n) :
    J.e W (diag n x) = V.deck (J.e W x) := by
  have he : (J.e W).toAddMonoidHom.comp (diag n) = V.deck.comp (J.e W).toAddMonoidHom := by
    apply slots_ext
    intro r j i hj
    simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,diag_single,
      shift_at j i hj,e,Base.coords_at _ _ _ j _ hj,
      Base.coords_at _ _ _ ((j+1)%5) _ (by omega),Base.valAt,V.action]
    exact (q_turn V.fill _ ((J.base W).length r i) j hj).symm
  exact DFunLike.congr_fun he x

theorem form (r : Fin n) :
    ∃ B : Linking, GoodForm B ∧ ∀ x y, V.link (J.e W x) (J.e W y) = 0 ↔
      ∑ i, B (x i) (y i) = 0 := by
  obtain ⟨B,hb⟩ := encode_link (J.onPair W r r)
  have one (x y : Presented) :
      enc (B x y) = V.link (J.e W (Pi.single r x)) (J.e W (Pi.single r y)) := hb x y
  have he (x y : GroupN n) :
      V.link (J.e W x) (J.e W y) = 0 ↔ ∑ i, B (x i) (y i) = 0 := by
    rw [J.total_pair W r,← ZMod.toAddCircle_eq_zero]
    change _ ↔ enc _ = 0
    simp only [map_sum,hb]
  refine ⟨B,⟨?_,?_,?_⟩,he⟩
  · intro x y
    apply ZMod.toAddCircle_injective
    change enc _ = enc _
    rw [one,one,V.sym]
  · intro x hx
    have hz := V.nd (J.e W (Pi.single r x)) (by
      intro y
      obtain ⟨z,rfl⟩ := (J.e W).surjective y
      apply (he _ _).mpr
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i=r
      · subst i; simp [hx]
      · simp [Pi.single_eq_of_ne hi])
    have ho : (Pi.single r x : GroupN n) = 0 := (J.e W).injective
      (hz.trans (map_zero _).symm)
    simpa using congrFun ho r
  · intro x y
    apply ZMod.toAddCircle_injective
    change enc _ = enc _
    rw [one,one,← diag_single,← diag_single,J.intertwine,J.intertwine,V.inv]

theorem transfer (r : Fin n) (N : AddSubgroup V.fill.H) (h : Admissible V N) :
    ∃ B : Linking, GoodForm B ∧
      Stable (N.comap (J.e W).toAddMonoidHom) ∧ Metabolic B (N.comap (J.e W).toAddMonoidHom) := by
  obtain ⟨B,hB,he⟩ := J.form W r
  refine ⟨B,hB,?_,?_⟩
  · intro x hx
    change J.e W (diag n x) ∈ N
    rw [J.intertwine]
    exact h.1 _ hx
  · intro x
    change J.e W x ∈ N ↔ ∀ y, J.e W y ∈ N → _
    rw [h.2]
    constructor
    · intro a y hy
      exact (he x y).mp (a _ hy)
    · intro a y hy
      obtain ⟨z,rfl⟩ := (J.e W).surjective y
      exact (he x z).mpr (a z hy)
end Gluing
end
end Paper
