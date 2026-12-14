module
public import Paper.Coordinates
public import Mathlib.Topology.Instances.AddCircle.Real
@[expose] public section
/-! Standard topological input distinct from the slice theorem. The linking
pairing takes values in R/Z (using the usual inclusion of Q/Z).
Amalgamation is only specified by its universal property and generation.
No presentation of the connected sum or its cover is assumed. -/
namespace Paper
open Knot846
noncomputable section
structure Data where
  ext : Exterior
  fill : Filling ext
  deck : fill.H →+ fill.H
  action : ∀ g, deck (fill.q g) = fill.q (ext.deck g)
  link : fill.H →+ fill.H →+ UnitAddCircle
  sym : ∀ x y, link x y = link y x
  nd : ∀ x, (∀ y, link x y = 0) → x = 0
  inv : ∀ x y, link (deck x) (deck y) = link x y

structure Inclusion (U V : Data) where
  group : U.ext.G →* V.ext.G
  mer : group U.ext.m = V.ext.m
  len : ∀ g, V.ext.len (group g) = U.ext.len g
  hom : U.fill.H →+ V.fill.H
  natural : ∀ (x : U.ext.K) (y : V.ext.K), group x.val = y.val →
    hom (U.fill.q x) = V.fill.q y
  isometry : ∀ x y, V.link (hom x) (hom y) = U.link x y

structure Gluing (U V : Data) (n : ℕ) where
  inc : Fin n → Inclusion U V
  orthogonal : ∀ r s, r ≠ s → ∀ x y, V.link ((inc r).hom x) ((inc s).hom y) = 0
  induction : ∀ C : V.ext.G → Prop, C 1 → C V.ext.m →
    (∀ r x, C ((inc r).group x)) → (∀ a b, C a → C b → C (a*b)) →
    (∀ a, C a → C a⁻¹) → ∀ a, C a
  glue : ∀ (H : Type) [Group H] (z : H) (f : Fin n → U.ext.G →* H),
    (∀ r, f r U.ext.m = z) → ∃ h : V.ext.G →* H, h V.ext.m = z ∧
      ∀ r x, h ((inc r).group x) = f r x

/-- A meridian-marked Wirtinger presentation with one crossing omitted. -/
structure Wirtinger (P : Exterior) (c : ℕ → Triple) (d : ℕ) where
  a : ℕ → P.G
  last : ∀ i, d ≤ i → a i = P.m
  length : ∀ i, P.len (a i) = 1
  rel : ∀ k, k < d → Satisfies a (c k)
  induction : ∀ C : P.G → Prop, C 1 → C P.m → (∀ i, C (a i)) →
    (∀ x y, C x → C y → C (x*y)) → (∀ x, C x → C x⁻¹) → ∀ x, C x
  extend : ∀ (H : Type) [Group H] (m : H) (b : ℕ → H),
    (∀ i, d ≤ i → b i = m) → (∀ k, k < d → Satisfies b (c k)) →
    ∃ f : P.G →* H, f P.m = m ∧ ∀ i, f (a i) = b i

variable {U V : Data} {n : ℕ}
namespace Gluing
variable (J : Gluing U V n) (W : Wirtinger U.ext cross 11)

def base : Base V.ext n where
  g r i := (J.inc r).group (W.a i)
  last r i hi := by rw [W.last i hi,(J.inc r).mer]
  length r i := by rw [(J.inc r).len,W.length]
  rel r k hk := by
    unfold Satisfies
    rw [← map_mul,← map_mul,W.rel _ hk]
  induction C h1 hm ha hmul hinv := by
    refine J.induction C h1 hm ?_ hmul hinv
    intro r
    apply W.induction (fun x => C ((J.inc r).group x))
    · rwa [map_one]
    · rwa [(J.inc r).mer]
    · exact ha r
    · intro a b h k; rw [map_mul]; exact hmul _ _ h k
    · intro a h; rw [map_inv]; exact hinv _ h
  extend H _ m b hl hr := by
    choose f hf h using fun r => W.extend H m (b r) (hl r) (hr r)
    obtain ⟨g,hg,he⟩ := J.glue H m f hf
    exact ⟨g,hg,fun r i => (he _ _).trans (h r i)⟩

def e := (J.base W).coords V.fill

theorem copy_gen (r : Fin n) (j i : ℕ) (hj : j < 5) :
    J.e W (Pi.single r (generatorAt j i)) =
      (J.inc r).hom (U.fill.q (U.ext.s j (W.a i) (W.length i))) := by
  rw [e,Base.coords_at _ _ _ _ _ hj,Base.valAt]
  symm
  apply (J.inc r).natural
  simp only [Base.letter,base,Exterior.s,map_mul,map_pow,map_inv,(J.inc r).mer]

theorem generator_formula (i : I55) :
    generatorAt (i.val/11) (i.val%11) = generator i := by
  rw [generatorAt,dite_eq_left (by omega)]
  exact congrArg generator (Fin.ext (by dsimp; omega))

def copy (r : Fin n) : Presented →+ V.fill.H := (J.e W).toAddMonoidHom.comp (slot r)

theorem copy_apply (r : Fin n) (x : Presented) :
    J.copy W r x = J.e W (Pi.single r x) := rfl

theorem copy_link (r s : Fin n) (x y : Presented) :
    V.link (J.copy W r x) (J.copy W s y) =
      if s = r then V.link (J.copy W r x) (J.copy W r y) else 0 := by
  split
  · subst s; rfl
  · rename_i h
    have he (t : Fin n) (u : Presented) : ∃ a, J.copy W t u = (J.inc t).hom a := by
      have hmem : ∀ v : Lattice, ∃ a, J.copy W t (relations.mkQ v) = (J.inc t).hom a := by
        intro v
        have hc (i : I55) : ∃ a, J.copy W t (generator i) = (J.inc t).hom a := by
          rw [copy_apply,← generator_formula i]
          exact ⟨_,J.copy_gen W _ _ _ (by omega)⟩
        choose a ha using hc
        refine ⟨∑ i, v i • a i,?_⟩
        conv_lhs => rw [← sum_expansion v]
        rw [map_sum,map_sum,map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [show Pi.single i (v i) = v i • (Pi.single i 1 : Lattice) by
          ext j; simp [Pi.single_apply],map_zsmul,map_zsmul,map_zsmul]
        exact congrArg (v i • ·) (ha i)
      obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective relations u
      exact hmem v
    obtain ⟨a,ha⟩ := he r x
    obtain ⟨b,hb⟩ := he s y
    rw [ha,hb,J.orthogonal _ _ (Ne.symm h)]

def onPair (r s : Fin n) : Presented →+ Presented →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun x => (V.link (J.copy W r x)).comp (J.copy W s)) (by
    intro x y
    apply AddMonoidHom.ext; intro z
    simp)

theorem pair_same (r s : Fin n) : J.onPair W r r = J.onPair W s s := by
  apply presented_ext
  intro i
  apply presented_ext
  intro k
  change V.link (J.copy W r (generator i)) (J.copy W r (generator k)) =
    V.link (J.copy W s (generator i)) (J.copy W s (generator k))
  simp only [copy_apply,← generator_formula i,← generator_formula k,
    J.copy_gen W _ (i.val/11) _ (by omega),J.copy_gen W _ (k.val/11) _ (by omega),
    Inclusion.isometry]

theorem total_pair (r : Fin n) (x y : GroupN n) :
    V.link (J.e W x) (J.e W y) = ∑ i, J.onPair W r r (x i) (y i) := by
  have expansion (v : GroupN n) : J.e W v = ∑ i, J.copy W i (v i) := by
    conv_lhs => rw [← sum_expansion v]
    rw [map_sum]; rfl
  rw [expansion,expansion,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [V.sym,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (by
    intro j _ hj; rw [copy_link,ite_eq_right hj]),V.sym,J.pair_same W r i]
  rfl
end Gluing
end
end Paper
