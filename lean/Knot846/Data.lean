module

public import Knot846.Fox

@[expose] public section

namespace Knot846

/-- The entire executable arithmetic input for the main obstruction.
Every inverse supplied to elimination must pass a ring identity. -/
def Arithmetic : Prop :=
  simple 0 0 t0 = true ∧ simple 1 3 t1 = true ∧ regular 0 0 t1 = true ∧
  ∀ d : F, d ≠ 0 →
    regular d 0 t0 = true ∧ regular 0 d t0 = true ∧ regular d (-3 / d) t1 = true

instance : Decidable Arithmetic := by unfold Arithmetic; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem units : root ^ 701 = 1 ∧ root ≠ 1 ∧ star root * root = 1 ∧
    root ^ 2803 = star root ∧ t0 ≠ 0 ∧ t0 ≠ 1 ∧ star t0 * t0 = 1 ∧
    t1 ≠ 0 ∧ t1 ≠ 1 ∧ star t1 * t1 = 1 := by
  decide +kernel
end Knot846
