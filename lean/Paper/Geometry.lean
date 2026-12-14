module
public import Paper.Assembly
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
@[expose] public section
/-!
Round balls with their subspace topologies. A locally flat proper disk
has, around each image point, a chart of pairs onto an open part of the
standard equatorial disk in the four-ball. The chart respects the ambient
boundary even at the boundary of the disk.
-/
namespace Paper
open Topology
noncomputable section

abbrev Plane := ℝ × ℝ
def sq (x : Plane) := x.1^2 + x.2^2
abbrev Disk := {x : Plane // sq x ≤ 1}
abbrev Ball := {x : Plane × Plane // sq x.1 + sq x.2 ≤ 1}
def rim (x : Disk) := sq x.val = 1
def outer (x : Ball) := sq x.val.1 + sq x.val.2 = 1
abbrev S1 := {x : Disk // rim x}
abbrev S3 := {x : Ball // outer x}

structure Loop where
  path : S1 → Ball
  embedding : IsEmbedding path
  sphere : ∀ u, outer (path u)

def flatModel (x : Disk) : Ball :=
  ⟨(x.val,0),by simpa [sq] using x.property⟩

def ProperFlat (d : Disk → Ball) : Prop :=
  IsEmbedding d ∧
  (∀ x, outer (d x) ↔ rim x) ∧
  ∀ x, ∃ U V : Set Ball, IsOpen U ∧ IsOpen V ∧ d x ∈ U ∧
    ∃ h : U ≃ₜ V, (∀ y, outer y.val ↔ outer (h y).val) ∧
      (∀ y, y.val ∈ Set.range d ↔ (h y).val ∈ Set.range flatModel)

def BoundsDisk (k : Loop) : Prop :=
  ∃ d : Disk → Ball, ProperFlat d ∧ ∀ u : S1, d u.val = k.path u

def forgetPlane (x : Ball) : Disk := ⟨x.val.1,by
  have hp : 0 ≤ sq x.val.2 := by unfold sq; positivity
  exact (le_add_of_nonneg_right hp).trans x.property⟩

theorem equatorial_embedding : IsEmbedding flatModel :=
  IsEmbedding.of_leftInverse (f:=forgetPlane) (fun _ => rfl)
    (by unfold forgetPlane; fun_prop) (by unfold flatModel; fun_prop)

theorem equatorial_rim (x : Disk) : outer (flatModel x) ↔ rim x := by
  simp [outer,flatModel,rim,sq]

def unknot : Loop where
  path := flatModel ∘ Subtype.val
  embedding := equatorial_embedding.comp IsEmbedding.subtypeVal
  sphere u := (equatorial_rim _).mpr u.property

theorem unknot_bounds : BoundsDisk unknot := by
  refine ⟨flatModel,⟨equatorial_embedding,equatorial_rim,?_⟩,fun _ => rfl⟩
  intro x
  exact ⟨Set.univ,Set.univ,isOpen_univ,isOpen_univ,Set.mem_univ _,
    Homeomorph.refl _,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

/-- Complement inside the boundary sphere, not inside the whole ball. -/
abbrev Complement (k : Loop) := {x : S3 // x.val ∉ Set.range k.path}

/-- The group itself is Mathlib's fundamental group. Geometry must provide
the marking and show that the length map is linking with the oriented knot. -/
structure Marking (k : Loop) where
  point : Complement k
  meridian : FundamentalGroup (Complement k) point
  length : FundamentalGroup (Complement k) point → ℤ
  add : ∀ g h, length (g*h) = length g + length h
  one : length meridian = 1

def Marking.exterior {k : Loop} (m : Marking k) : Exterior where
  G := FundamentalGroup (Complement k) m.point
  m := m.meridian
  len := m.length
  mul := m.add
  mer := m.one

/-- Supply the topological filling and linking data on this actual group.
Filling is characterized by abelianization killing the fifth power. -/
structure Geometric where
  knot : Loop
  mark : Marking knot
  fill : Filling mark.exterior
  deck : fill.H →+ fill.H
  action : ∀ g, deck (fill.q g) = fill.q (mark.exterior.deck g)
  link : fill.H →+ fill.H →+ UnitAddCircle
  sym : ∀ x y, link x y = link y x
  nd : ∀ x, (∀ y, link x y = 0) → x = 0
  inv : ∀ x y, link (deck x) (deck y) = link x y

def Geometric.data (g : Geometric) : Data :=
  ⟨g.mark.exterior,g.fill,g.deck,g.action,g.link,g.sym,g.nd,g.inv⟩

end
end Paper
