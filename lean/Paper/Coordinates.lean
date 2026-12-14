module
public import Paper.Filling
@[expose] public section
namespace Paper
open Knot846
noncomputable section
variable {n : ℕ} {P : Exterior}

def abLetter : Letter n → Multiplicative (GroupN n)
  | .meridianPower => 1
  | .arc r j i => Multiplicative.ofAdd (Pi.single r (generatorAt j i))

theorem ab_rel : Rel (abLetter (n:=n)) := by
  intro r k
  have h := abelianized ⟨k.val/11,by omega⟩ ⟨k.val%11,by omega⟩
  have h' := congrArg (fun x : Presented =>
    Multiplicative.ofAdd (Pi.single r x : GroupN n)) h
  by_cases hj : k.val / 11 = 4 <;>
    simp only [wordPair,evalW,side,hj,ite_true,ite_false,List.nil_append,List.cons_append,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,abLetter,mul_one,one_mul,
      Pi.single_add] at h' ⊢ <;> exact h'

theorem ab_last : TrivialLast (abLetter (n:=n)) := by
  intro r j i hj hi
  simp [abLetter,generatorAt,show ¬ i < 11 by omega]

def slot (r : Fin n) : Presented →+ GroupN n :=
  AddMonoidHom.mk' (fun x => Pi.single r x) (fun _ _ => Pi.single_add _ _ _)

theorem slots_ext {D : Type} [AddCommGroup D] (f g : GroupN n →+ D)
    (h : ∀ r j i, j < 5 → f (Pi.single r (generatorAt j i)) =
      g (Pi.single r (generatorAt j i))) : f = g := by
  have h1 (r : Fin n) : f.comp (slot r) = g.comp (slot r) := by
    apply presented_ext
    intro i
    have hi : generatorAt (i.val/11) (i.val%11) = generator i := by
      rw [generatorAt,dite_eq_left (by omega)]
      exact congrArg generator (Fin.ext (by dsimp; omega))
    have e := h r _ (i.val%11) (show i.val/11 < 5 by omega)
    rw [hi] at e
    exact e
  apply AddMonoidHom.ext
  intro v
  rw [← sum_expansion v,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (h1 i) (v i)

namespace Base
variable (A : Base P n) (Q : Filling P)

theorem backward_exists :
    ∃ f : Q.H →+ GroupN n, ∀ r j i, j < 5 →
      f (A.valAt Q r j i) = Pi.single r (generatorAt j i) := by
  obtain ⟨v,hz,hv⟩ := A.extend_cover abLetter ab_last ab_rel
  obtain ⟨f,hf⟩ := Q.factor (GroupN n) (fun x => (v x).toAdd)
    (by intro x y; simp) (by rw [hz]; rfl)
  refine ⟨f,fun r j i hj => ?_⟩
  rw [valAt,hf,hv r j i hj]
  rfl

theorem forward_bijective : Function.Bijective (A.forward Q) := by
  obtain ⟨f,h⟩ := A.backward_exists Q
  have hleft : f.comp (A.forward Q) = AddMonoidHom.id (GroupN n) := by
    apply slots_ext
    intro r j i hj
    rw [AddMonoidHom.comp_apply,A.forward_gen Q _ _ _ hj,h r j i hj]
    rfl
  have hright : (A.forward Q).comp f = AddMonoidHom.id Q.H := by
    have he := A.hom_ext
      (additive (fun x => A.forward Q (f (Q.q x))) (by intro a b; simp [Q.mul]))
      (additive Q.q Q.mul) (by simp [additive,Q.kill]) (by
        intro r j i hj
        change Multiplicative.ofAdd (A.forward Q (f (A.valAt Q r j i))) =
          Multiplicative.ofAdd (A.valAt Q r j i)
        rw [h r j i hj,A.forward_gen Q _ _ _ hj])
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := Q.onto x
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he y)
  exact ⟨Function.LeftInverse.injective (g := f) (fun x => DFunLike.congr_fun hleft x),
    fun x => ⟨f x,DFunLike.congr_fun hright x⟩⟩

def coords : GroupN n ≃+ Q.H := AddEquiv.ofBijective (A.forward Q) (A.forward_bijective Q)

theorem coords_at (r : Fin n) (j i : ℕ) (hj : j < 5) :
    A.coords Q (Pi.single r (generatorAt j i)) = A.valAt Q r j i :=
  A.forward_gen Q r j i hj
end Base

def Exterior.deck (P : Exterior) (x : P.K) : P.K :=
  ⟨P.m * x.val * P.m⁻¹,by change P.off _ = 0; simp⟩

theorem deck_s (g : P.G) (hg : P.len g = 1) (j : ℕ) :
    P.deck (P.s j g hg) = P.s (j+1) g hg := by
  apply Subtype.ext
  simp only [Exterior.deck,Exterior.s,pow_succ]
  group

theorem turn (g : P.G) (hg : P.len g = 1) :
    P.s 5 g hg = P.z * P.s 0 g hg * P.z⁻¹ := by
  apply Subtype.ext
  simp only [Exterior.s,Exterior.z,Subgroup.coe_mul,Subgroup.coe_inv]
  group

theorem q_turn (Q : Filling P) (g : P.G) (hg : P.len g = 1) (j : ℕ) (hj : j < 5) :
    Q.q (P.deck (P.s j g hg)) = Q.q (P.s ((j+1)%5) g hg) := by
  rw [deck_s]
  by_cases h : j=4
  · subst j
    have hi : Q.q P.z⁻¹ = 0 := by
      have hh := Q.mul P.z P.z⁻¹
      simpa [Q.kill,q_one] using hh.symm
    change Q.q (P.s 5 g hg) = Q.q (P.s 0 g hg)
    rw [turn,Q.mul,Q.mul,Q.kill,hi,zero_add,add_zero]
  · rw [Nat.mod_eq_of_lt (show j+1 < 5 by omega)]

theorem shift_at (j i : ℕ) (hj : j < 5) :
    shift (generatorAt j i) = generatorAt ((j+1)%5) i := by
  by_cases hi : i < 11
  · rw [generatorAt,dite_eq_left (by omega),shift_gen,generatorAt,
      dite_eq_left (by omega)]
    apply congrArg generator
    apply Fin.ext
    dsimp [layerNext]
    omega
  · simp [generatorAt,hi,shift,eigenStep]
end
end Paper
