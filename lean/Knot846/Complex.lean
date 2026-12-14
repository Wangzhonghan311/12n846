module

public import Knot846.Words
public import Knot846.Order
public import Knot846.Local
@[expose] public section

/-!
Full evaluated Fox boundaries of the given positive-word presentation.
Keep the common meridian-power coordinate through the chain identity.
Only then project the kernel to the remaining coordinates.
-/
namespace Knot846
open Polynomial Matrix
noncomputable section
variable {n : ℕ}

abbrev Idx (n : ℕ) := I55 × Fin n
abbrev Chains (n : ℕ) := Loc × (Idx n → Loc)

def edge (χ : Character n) (k : Idx n) : Loc :=
  toLoc (weight χ (.arc k.2 (k.1.val/11) (k.1.val%11))) - 1

def dOne (χ : Character n) : Chains n →ₗ[Loc] Loc where
  toFun x := x.1 * toLoc (X-1) + ∑ k, x.2 k * edge χ k
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,
      Finset.sum_add_distrib]; ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul,mul_add,Finset.mul_sum,mul_assoc]

def basisLetter (a : Letter n) : Chains n :=
  (match a with | .meridianPower => 1 | .arc .. => 0, fun k => toLoc (delta k a))

def GoodLetter : Letter n → Prop
  | .meridianPower => True
  | .arc _ j _ => j < 5

theorem boundary_letter (χ : Character n) (a : Letter n) (ha : GoodLetter a) :
    dOne χ (basisLetter a) = toLoc (weight χ a) - 1 := by
  cases a with
  | meridianPower => simp [dOne,basisLetter,delta,weight]
  | arc r j i =>
    change j < 5 at ha
    by_cases hi : i < 11
    · let p : Fin 55 := ⟨11*j+i, by omega⟩
      have hp : p.val = 11*j+i := rfl
      have h : basisLetter (.arc r j i) = (0,Pi.single (p,r) (1:Loc)) := by
        refine Prod.ext rfl ?_
        funext ⟨k,s⟩
        by_cases hs : r = s
        · subst s
          by_cases hk : k = p
          · subst k
            simp [basisLetter,delta,hit,hi,hp,Nat.mod_eq_of_lt ha]
          · have hne : k.val ≠ 11*j+i := fun h => hk (Fin.ext (h.trans hp.symm))
            simp [basisLetter,delta,hit,hi,Nat.mod_eq_of_lt ha,hne,hk]
        · simp [basisLetter,delta,hs,Ne.symm hs]
      have h1 : p.val/11 = j := by omega
      have h2 : p.val%11 = i := by omega
      rw [h]
      simp [dOne,Pi.single_apply,ite_mul,edge,h1,h2]
    · have hzero : generatorAt j i = 0 := by simp [generatorAt,hi]
      simp [dOne,basisLetter,weight,hzero,delta,hit,hi]

def fullDerivative (χ : Character n) : List (Letter n) → Chains n
  | [] => 0
  | a :: w => basisLetter a + toLoc (weight χ a) • fullDerivative χ w

theorem chain_rule (χ : Character n) (w : List (Letter n)) (h : ∀ a ∈ w, GoodLetter a) :
    dOne χ (fullDerivative χ w) = toLoc (w.map (weight χ)).prod - 1 := by
  induction w with
  | nil => simp [fullDerivative]
  | cons a w ih =>
    rw [fullDerivative,map_add,boundary_letter χ a (h a List.mem_cons_self),
      map_smul,ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),smul_eq_mul,
      List.map_cons,List.prod_cons,map_mul]
    ring

theorem derivative_coordinate (χ : Character n) (w : List (Letter n)) (k : Idx n) :
    (fullDerivative χ w).2 k = toLoc (prefixDerivative χ k w) := by
  induction w with
  | nil => simp [fullDerivative,prefixDerivative]
  | cons a w ih =>
    simp only [fullDerivative,Prod.snd_add,Pi.add_apply,Prod.smul_snd,Pi.smul_apply,ih,
      prefixDerivative,map_add,map_mul,smul_eq_mul]
    rfl

theorem side_good (r : Fin n) (j u v : ℕ) (hj : j < 5) :
    ∀ a ∈ side r j u v, GoodLetter a := by
  have h' : (j+1)%5 < 5 := Nat.mod_lt _ (by decide)
  by_cases he : j = 4 <;> simp [side,he,GoodLetter,hj,h']

def dTwoRow (χ : Character n) (k : Idx n) : Chains n :=
  fullDerivative χ (wordPair k.2 k.1).1 - fullDerivative χ (wordPair k.2 k.1).2

theorem boundary_squared (χ : Character n) (k : Idx n) : dOne χ (dTwoRow χ k) = 0 := by
  have h : k.1.val/11 < 5 := by omega
  rw [dTwoRow,map_sub,chain_rule χ (wordPair k.2 k.1).1,
    chain_rule χ (wordPair k.2 k.1).2,words_agree,sub_self]
  all_goals unfold wordPair; apply side_good; exact h

abbrev Cycles (χ : Character n) := LinearMap.ker (dOne χ)
def dTwo (χ : Character n) (k : Idx n) : Cycles χ :=
  ⟨dTwoRow χ k,LinearMap.mem_ker.mpr (boundary_squared χ k)⟩

/-- First homology of this explicit, localized two-boundary complex. -/
abbrev FoxH1 (χ : Character n) :=
  (Cycles χ) ⧸ Submodule.span Loc (Set.range (dTwo χ))

def forgetZ (χ : Character n) : Cycles χ →ₗ[Loc] (Idx n → Loc) :=
  (LinearMap.snd Loc Loc (Idx n → Loc)).comp (Cycles χ).subtype

theorem forgetZ_bijective (χ : Character n) : Function.Bijective (forgetZ χ) := by
  constructor
  · rintro ⟨⟨a,x⟩,ha⟩ ⟨⟨b,y⟩,hb⟩ h
    change x = y at h
    subst y
    change a * toLoc (X-1) + ∑ k, x k * edge χ k = 0 at ha
    change b * toLoc (X-1) + ∑ k, x k * edge χ k = 0 at hb
    have hab := step_unit.mul_right_cancel (add_right_cancel (ha.trans hb.symm))
    subst b
    rfl
  · intro x
    obtain ⟨u,hu⟩ := step_unit
    let v := ∑ k, x k * edge χ k
    refine ⟨⟨(-v * ↑u⁻¹,x),?_⟩,rfl⟩
    change -v * (↑u⁻¹:Loc) * toLoc (X-1) + v = 0
    rw [← hu,mul_assoc,Units.inv_mul,mul_one,neg_add_cancel]

def localFox (χ : Character n) := toLoc.mapMatrix (deletedFox χ)

theorem project_row (χ : Character n) (k : Idx n) :
    forgetZ χ (dTwo χ k) = (localFox χ).row k := by
  funext l
  change (dTwoRow χ k).2 l = toLoc (prefixDerivative χ l (wordPair k.2 k.1).1 -
    prefixDerivative χ l (wordPair k.2 k.1).2)
  simp only [dTwoRow,Prod.snd_sub,Pi.sub_apply,derivative_coordinate,map_sub]

/-- Projection induces an explicit isomorphism of quotients. -/
def fox_presentation (χ : Character n) : FoxH1 χ ≃ₗ[Loc] Coker (localFox χ) := by
  let e := LinearEquiv.ofBijective (forgetZ χ) (forgetZ_bijective χ)
  refine Submodule.Quotient.equiv _ _ e ?_
  rw [Submodule.map_span,range_vecMulLinear,← Set.range_comp]
  have he : e.toLinearMap ∘ dTwo χ = (localFox χ).row := funext (project_row χ)
  rw [he]

theorem order_formula (χ : Character n) {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I Loc} (f : FoxH1 χ ≃ₗ[Loc] Coker A) :
    Associated A.det (toLoc (deletedFox χ).det) := by
  have h := order_intrinsic (f.symm.trans (fox_presentation χ))
  rw [RingHom.map_det]
  exact associated_of_dvd_dvd h.1 h.2
end
end Knot846
