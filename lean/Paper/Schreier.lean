module
public import Paper.Cover
@[expose] public section
namespace Paper
open Knot846
abbrev Triple := ℕ × ℕ × ℕ
def cross (k : ℕ) : Triple := relators[k]?.getD (0,0,0)
def Satisfies {H : Type} [Group H] (a : ℕ → H) (c : Triple) : Prop :=
  a c.1 * a c.2.1 = a c.2.2 * a c.1

/-- The base group of the amalgam, specified by its universal property. -/
structure Base (P : Exterior) (n : ℕ) where
  g : Fin n → ℕ → P.G
  last : ∀ r i, 11 ≤ i → g r i = P.m
  length : ∀ r i, P.len (g r i) = 1
  rel : ∀ r k, k < 11 → Satisfies (g r) (cross k)
  induction : ∀ C : P.G → Prop, C 1 → C P.m → (∀ r i, C (g r i)) →
    (∀ a b, C a → C b → C (a*b)) → (∀ a, C a → C a⁻¹) → ∀ a, C a
  extend : ∀ (H : Type) [Group H] (m : H) (b : Fin n → ℕ → H),
    (∀ r i, 11 ≤ i → b r i = m) → (∀ r k, k < 11 → Satisfies (b r) (cross k)) →
    ∃ f : P.G →* H, f P.m = m ∧ ∀ r i, f (g r i) = b r i

variable {P : Exterior} {n : ℕ} {H : Type} [Group H]

def evalW (b : Letter n → H) (w : List (Letter n)) := (w.map b).prod

def Rel (b : Letter n → H) : Prop :=
  ∀ r k, evalW b (wordPair r k).1 = evalW b (wordPair r k).2

def TrivialLast (b : Letter n → H) : Prop :=
  ∀ r j i, j < 5 → 11 ≤ i → b (.arc r j i) = 1

def runner (b : Letter n → H) (r : Fin n) (i : ℕ) : Run H :=
  ⟨1,fun j => b (.arc r j.val i) * (if j.val = 4 then b .meridianPower else 1)⟩

theorem next_val (j : Sheet) : (j+1).val = (j.val+1)%5 := by
  exact (show ∀ k : Sheet, (k+1).val = (k.val+1)%5 by decide) j

theorem run_side (b : Letter n → H) (r : Fin n) (j : Sheet) (u v : ℕ) :
    (runner b r u * runner b r v).atSheet j =
      evalW b (side r j.val u v) * (if (j+1).val=4 then b .meridianPower else 1) := by
  by_cases hj : j.val=4 <;> simp [runner,Run.at_mul,evalW,side,hj,next_val,mul_assoc]

theorem rel_runner (b : Letter n → H) :
    Rel b ↔ ∀ r k, k < 11 → Satisfies (runner b r) (cross k) := by
  constructor
  · intro h r k hk
    apply Run.ext
    · rfl
    · intro j
      have hj : j.val < 5 := ZMod.val_lt j
      let i : I55 := ⟨11*j.val+k, by omega⟩
      have hi : i.val = 11*j.val+k := rfl
      have e := h r i
      simp only [wordPair,show i.val/11=j.val by omega,show i.val%11=k by omega] at e
      rw [run_side,run_side]
      exact congrArg (· * _) e
  · intro h r i
    let j : Sheet := ↑(i.val/11)
    have hj : j.val = i.val/11 := ZMod.val_natCast_of_lt (by omega)
    have e := congrArg (fun x : Run H => x.atSheet j) (h r (i.val%11) (by omega))
    rw [run_side,run_side,hj] at e
    exact mul_right_cancel e

namespace Base
variable (A : Base P n)

def letter : Letter n → P.K
  | .meridianPower => P.z
  | .arc r j i => P.s j (A.g r i) (A.length r i)

theorem trivial_last : TrivialLast A.letter := by
  intro r j i _ hi
  have hh : ∀ (a : P.G) (ha : P.len a = 1), a = P.m → P.s j a ha = 1 := by
    rintro a ha rfl
    exact P.s_mer j
  exact hh _ (A.length r i) (A.last r i hi)

theorem off_g (r : Fin n) (i : ℕ) : P.off (A.g r i) = 1 := by
  simp [Exterior.off,A.length]

def runGroup (a : P.G) : Run P.K := ⟨P.off a, fun j => P.track j a⟩
theorem runGroup_mul (a b : P.G) : runGroup (P:=P) (a*b) = runGroup a * runGroup b := by
  apply Run.ext
  · exact P.off_mul _ _
  · exact fun j => P.track_mul j a b

theorem run_arc (r : Fin n) (i : ℕ) :
    runGroup (P:=P) (A.g r i) = runner A.letter r i := by
  apply Run.ext
  · exact A.off_g r i
  · exact fun j => P.track_step j _ (A.length r i)

theorem rel_lift : Rel A.letter := by
  apply (rel_runner _).mpr
  intro r k hk
  have h := congrArg (runGroup (P:=P)) (A.rel r k hk)
  rw [runGroup_mul,runGroup_mul,A.run_arc,A.run_arc,A.run_arc] at h
  exact h

theorem power_image (z : H) (f : P.G →* Run H) (hm : f P.m = Run.mer z)
    (j : ℕ) (hj : j ≤ 5) :
    (f (P.m^j)).d = j ∧ (f (P.m^j)).atSheet 0 = if j=5 then z else 1 := by
  rw [map_pow,hm]
  exact Run.mer_pow z _ hj

theorem run_extend (b : Letter n → H) (hb : TrivialLast b) (hr : Rel b) :
    ∃ f : P.G →* Run H, f P.m = Run.mer (b .meridianPower) ∧
      (∀ r i, f (A.g r i) = runner b r i) ∧ ∀ a, (f a).d = P.off a := by
  obtain ⟨f,hf,hg⟩ := A.extend (Run H) (Run.mer (b .meridianPower)) (runner b)
    (by
      intro r i hi
      apply Run.ext
      · rfl
      · intro j
        change b (.arc r j.val i) * _ = _
        rw [hb r j.val i (ZMod.val_lt j) hi,one_mul]
        rfl) ((rel_runner b).mp hr)
  refine ⟨f,hf,hg,A.induction _ ?_ ?_ ?_ ?_ ?_⟩
  · simp
  · rw [hf, P.off_mer]; rfl
  · intro r i; rw [hg, A.off_g]; rfl
  · intro x y hx hy; rw [map_mul,Run.d_mul,hx,hy,P.off_mul]
  · intro x hx; rw [map_inv,Run.d_inv,hx,P.off_inv]

/-- Every assignment satisfying the lifted relators extends. -/
theorem extend_cover (b : Letter n → H) (hb : TrivialLast b) (hr : Rel b) :
    ∃ f : P.K →* H, f P.z = b .meridianPower ∧
      ∀ r j i, j < 5 → f (A.letter (.arc r j i)) = b (.arc r j i) := by
  obtain ⟨F,hm,hg,hd⟩ := A.run_extend b hb hr
  let f : P.K →* H := {
    toFun x := (F x.val).atSheet 0
    map_one' := by simp
    map_mul' x y := by simp [hd] }
  refine ⟨f,?_,?_⟩
  · exact (power_image (P:=P) _ F hm 5 le_rfl).2.trans (by simp)
  · intro r j i hj
    let a := A.letter (.arc r j i)
    have he : a.val * P.m^(j+1) = P.m^j * A.g r i := by
      change P.m^j * A.g r i * (P.m^(j+1))⁻¹ * _ = _
      group
    have ht := congrArg (fun x => (F x).atSheet 0) he
    obtain ⟨h₁,h₂⟩ := power_image (P:=P) _ F hm j (by omega)
    have h₃ := (power_image (P:=P) _ F hm (j+1) (by omega)).2
    rw [map_mul,map_mul,Run.at_mul,Run.at_mul,h₁,h₂,hd,P.off_k,add_zero,h₃,hg,
      ite_eq_right (show j≠5 by omega),one_mul,zero_add] at ht
    simp only [runner,ZMod.val_natCast_of_lt hj,show j+1=5 ↔ j=4 by omega] at ht
    exact mul_right_cancel ht

theorem hom_ext (f g : P.K →* H) (hz : f P.z = g P.z)
    (hs : ∀ r j i, j < 5 → f (A.letter (.arc r j i)) = g (A.letter (.arc r j i))) :
    f = g := by
  have hstep (x : P.G) (hx : P.len x = 1)
      (he : ∀ j, j < 5 → f (P.s j x hx) = g (P.s j x hx)) (j : Sheet) :
      f (P.track j x) = g (P.track j x) := by
    rw [P.track_step j x hx,map_mul,map_mul,he j.val (ZMod.val_lt j)]
    split <;> simp [hz]
  have h : ∀ a j, f (P.track j a) = g (P.track j a) := by
    apply A.induction
    · intro j
      have : P.track j 1 = 1 := by apply Subtype.ext; simp [Exterior.track]
      simp [this]
    · exact hstep _ P.mer (fun j _ => by simp [P.s_mer])
    · exact fun r i => hstep _ (A.length r i) (fun j hj => hs r j i hj)
    · intro x y hx hy j
      rw [P.track_mul,map_mul,map_mul,hx,hy]
    · intro x hx j
      have hi : P.track j x⁻¹ = (P.track (j+P.off x⁻¹) x)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← P.track_mul,inv_mul_cancel]
        apply Subtype.ext; simp [Exterior.track]
      rw [hi,map_inv,map_inv,hx]
  exact MonoidHom.ext fun x => by simpa only [P.track_k] using h x.val 0
end Base
end Paper
