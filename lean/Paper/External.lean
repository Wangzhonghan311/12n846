module
import all Init.Data.Array.Basic
public import Paper.Fox
public import Paper.Geometry
public import Paper.Redundant
@[expose] public section
/-!
Interfaces for published topology. No declaration here has a proof of the
external statements. In particular the external slice condition is formulated
over the Laurent ring for the bar homology of the kernel, independently of any
diagram, connected-sum argument, coordinate choice, or Fox matrix.
-/
namespace Paper
open Knot846
noncomputable section

/-- A generator of the order ideal. For a finitely generated module over
the Laurent PID a diagonal presentation gives this condition, with zero
diagonal entries allowed in the presence of a free part. -/
inductive AlexanderOrder (D : Data) (η : D.fill.H →+ F) (p : L) : Prop where
  | ofSquare {C : Type} [AddCommGroup C] [Module L C] (b : Module.Basis D.ext.K L C)
      {I : Type} [Fintype I] [DecidableEq I] (T : Matrix I I L)
      (e : Bar.H₁ b (twist D η) ≃ₗ[L] Coker T)
      (ha : Associated T.det p) : AlexanderOrder D η p

open Classical in
def correction (D : Data) (η : D.fill.H →+ F) : ℕ := if η = 0 then 0 else 1

/-- Consequence of the Kirk–Livingston theorem in the (5,701) case, for
a single marked exterior. We even allow the zero order to pass. -/
def KLCondition (D : Data) : Prop :=
  ∃ N : AddSubgroup D.fill.H, Admissible D N ∧
    ∀ η : D.fill.H →+ F, (∀ x ∈ N, η x = 0) →
      ∃ p, AlexanderOrder D η p ∧ (p = 0 ∨ KLNorm (correction D η) p)

abbrev PD := Array (ℕ × ℕ × ℕ × ℕ)
def markArc (d : PD) (k : ℕ) := (d.filter (fun r => r.1 < k)).size % d.size
def extract (d : PD) : ℕ → Triple := fun k =>
  (d.map (fun (a,b,c,f) =>
    if f = b%(2*d.size) + 1 then (markArc d b,markArc d a,markArc d c)
    else (markArc d b,markArc d c,markArc d a)))[k]?.getD (0,0,0)

/-- Local and labelling checks only. Realization is a separate hypothesis. -/
def labelsOK (d : PD) : Bool :=
  let m := 2*d.size
  decide (0 < d.size) &&
  (d.all fun (a,b,c,f) => decide (a ∈ Set.Icc 1 m ∧ b ∈ Set.Icc 1 m ∧ c ∈ Set.Icc 1 m ∧
    f ∈ Set.Icc 1 m ∧ c = a%m+1 ∧ (f=b%m+1 ∨ b=f%m+1) ∧ markArc d b = markArc d f)) &&
  ((List.range m).all fun i =>
    (d.toList.flatMap fun (a,b,c,f) => [a,b,c,f]).count (i+1) == 2) &&
  (d.toList.map Prod.fst).eraseDups.length == d.size

theorem pd_input : labelsOK pd = true ∧ pd.size - 1 = 11 := by decide +kernel
theorem extract_pd : extract pd = cross := by rfl

/-- Abstract oriented knots, their standard invariants, and the operation of
taking n identical copies. Their geometric interpretation is external. -/
structure World where
  Knot : Type
  Top : Type
  Smooth : Type
  [topGroup : AddCommGroup Top]
  [smoothGroup : AddCommGroup Smooth]
  geom : Knot → Geometric
  diagram : Knot → PD → Prop
  copies : Knot → ℕ → Knot
  top : Knot → Top
  smooth : Knot → Smooth
  forget : Smooth →+ Top
attribute [instance] World.topGroup World.smoothGroup

def World.data (T : World) (K : T.Knot) : Data := (T.geom K).data

def World.slice (T : World) (K : T.Knot) : Prop := BoundsDisk (T.geom K).knot

/-- Standard marked Wirtinger theorem, with a convention for which
conjugation the oriented overpass gives. -/
def DiagramTheorem (T : World) : Prop :=
  ∀ K d, T.diagram K d → labelsOK d = true →
    Nonempty (FullWirtinger (T.data K).ext (extract d) (d.size - 1))

/-- van Kampen and the two-point sphere lift, with natural inclusions of
the oriented summands and the induced linking forms. -/
def SumTheorem (T : World) : Prop :=
  ∀ K n, 0 < n → Nonempty (Gluing (T.data K) (T.data (T.copies K n)) n)

/-- Local flatness is required in the intended interpretation of slice.
Group H1 in degree one uses the usual comparison with space homology. -/
def KirkLivingston (T : World) : Prop :=
  ∀ K, T.slice K → KLCondition (T.data K)

/-- Standard facts about concordance. No implication from topological
sliceness to smooth sliceness is used. -/
structure ConcordanceLaws (T : World) : Prop where
  add : ∀ K n, 0 < n → T.top (T.copies K n) = n • T.top K
  zero : ∀ K, T.top K = 0 → T.slice K
  forget : ∀ K, T.forget (T.smooth K) = T.top K
end
end Paper
