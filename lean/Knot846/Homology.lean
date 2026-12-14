module

public import Knot846.Linking
public import Knot846.Compute

@[expose] public section

/-! Work on the actual quotient of the integer presentation.
The determinant of the integral presentation is reduced in the kernel. -/
namespace Knot846
open Finset

theorem cover_det : cover.det = -491401 := cover_det_of_run cover_checked
theorem order_presented : Nat.card Presented = 701^2 := card_presented cover_det

noncomputable def coord : Presented ≃+ F × F :=
  AddEquiv.ofBijective coordinates (coordinates_bijective cover_det)

theorem coord_gen (i : I55) : coord (generator i) = levels i := coordinates_generator i

noncomputable def shift (v : Presented) : Presented := coord.symm (eigenStep (coord v))
theorem shift_gen (i : I55) : shift (generator i) = generator (layerNext i) := by
  apply coord.injective
  rw [shift,coord.apply_symm_apply]
  exact (coordinates_deck i).symm

abbrev GroupN (n : ℕ) := Fin n → Presented
abbrev Linking := Presented →+ Presented →+ F

/-- This specification uses only additive groups and the shift on
the displayed presentation. The actual topological linking form need
not be calculated to apply the obstruction. -/
def GoodForm (B : Linking) : Prop :=
  (∀ x y, B x y = B y x) ∧ (∀ x, (∀ y, B x y = 0) → x = 0) ∧
  (∀ x y, B (shift x) (shift y) = B x y)

variable {n : ℕ}
def Stable (M : AddSubgroup (GroupN n)) : Prop :=
  ∀ x ∈ M, (fun i => shift (x i)) ∈ M

def Metabolic (B : Linking) (M : AddSubgroup (GroupN n)) : Prop :=
  ∀ x, x ∈ M ↔ ∀ y ∈ M, ∑ i, B (x i) (y i) = 0

theorem smul_val {W : Type} [AddCommGroup W] [Module F W] (c : F) (x : W) :
    c • x = c.val • x := by
  rw [← Nat.cast_smul_eq_nsmul F,ZMod.natCast_zmod_val]

noncomputable def transported (B : Linking) : Form :=
  LinearMap.mk₂ F (fun x y => B (coord.symm x) (coord.symm y))
    (by intro x y z; rw [map_add,map_add,AddMonoidHom.add_apply])
    (by
      intro c x z
      rw [smul_val,smul_val,map_nsmul,map_nsmul,AddMonoidHom.nsmul_apply])
    (by intro x y z; rw [map_add,map_add])
    (by intro c x z; rw [smul_val,smul_val,map_nsmul,map_nsmul])

theorem transport_good {B : Linking} (h : GoodForm B) :
    (transported B).IsSymm ∧ (transported B).Nondegenerate ∧ Preserved (transported B) := by
  obtain ⟨hs,hn,hp⟩ := h
  have sym : (transported B).IsSymm := ⟨fun _ _ => hs _ _⟩
  have sep : (transported B).SeparatingLeft := by
    intro x hx
    apply coord.symm.injective
    rw [map_zero]
    apply hn
    intro y
    obtain ⟨y,rfl⟩ := coord.symm.surjective y
    exact hx y
  refine ⟨sym,⟨sep,fun y hy => sep _ (fun x => (sym.eq _ _).trans (hy x))⟩,?_⟩
  intro x y
  have hp' := hp (coord.symm x) (coord.symm y)
  simp only [shift,coord.apply_symm_apply] at hp'
  exact hp'

noncomputable def convertN (n : ℕ) : GroupN n ≃+ Space n where
  toFun x := (fun i => (coord (x i)).1,fun i => (coord (x i)).2)
  invFun z i := coord.symm (z.1 i,z.2 i)
  left_inv x := by funext i; simp
  right_inv z := by simp
  map_add' x y := by ext i <;> simp

noncomputable def transferred (M : AddSubgroup (GroupN n)) : Submodule F (Space n) where
  carrier := {z | (convertN n).symm z ∈ M}
  zero_mem' := by change (convertN n).symm 0 ∈ M; rw [map_zero]; exact M.zero_mem
  add_mem' {x y} hx hy := by
    change (convertN n).symm (x+y) ∈ M
    rw [map_add]
    exact M.add_mem hx hy
  smul_mem' c z hz := by
    change (convertN n).symm (c • z) ∈ M
    rw [smul_val,map_nsmul]
    exact M.nsmul_mem hz _

theorem transferred_stable (M : AddSubgroup (GroupN n)) (h : Stable M) :
    Invariant (transferred M) := by
  intro z hz
  have eq : (convertN n).symm (deck z) = fun i => shift ((convertN n).symm z i) := by
    funext i
    change coord.symm (210 * z.1 i,464 * z.2 i) =
      shift (coord.symm (z.1 i,z.2 i))
    rw [shift,coord.apply_symm_apply]
    rfl
  change (convertN n).symm (deck z) ∈ M
  rw [eq]
  exact h _ hz

theorem transferred_metabolic (B : Linking) (M : AddSubgroup (GroupN n))
    (h : Metabolic B M) : IsMetabolizer (transported B) (transferred M) := by
  intro x
  change (convertN n).symm x ∈ M ↔ _
  rw [h]
  constructor
  · intro hx y hy
    exact hx ((convertN n).symm y) hy
  · intro hx y hy
    obtain ⟨v,rfl⟩ := (convertN n).symm.surjective y
    exact hx v hy

noncomputable def character (z : Space n) : GroupN n →+ F :=
  AddMonoidHom.mk' (fun x => pairing z (convertN n x)) (by
    intro x y
    rw [map_add]
    simp only [pairing, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring)

theorem character_single (z : Space n) (i : Fin n) (v : Presented) :
    character z (Pi.single i v) = z.1 i * (coord v).1 + z.2 i * (coord v).2 := by
  change ∑ j, (z.1 j * (coord ((Pi.single i v : GroupN n) j)).1 +
    z.2 j * (coord ((Pi.single i v : GroupN n) j)).2) = _
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji => by
    simp [Pi.single_eq_of_ne hji]),Pi.single_eq_same]

theorem annihilates (M : AddSubgroup (GroupN n)) {z : Space n}
    (hz : ∀ x ∈ transferred M, pairing z x = 0) :
    ∀ x ∈ M, character z x = 0 := by
  intro x hx
  apply hz (convertN n x)
  change (convertN n).symm (convertN n x) ∈ M
  rwa [(convertN n).symm_apply_apply]
end Knot846
