module

import all Init.Data.Array.Basic
public import Knot846.Data
public meta import Knot846.Data

@[expose] public section

/-! This file isolates the single compiler-backed computation. -/
namespace Knot846

theorem arithmetic_checked : Arithmetic := by native_decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem cover_checked : runPacked (·⁻¹) coverQ = some (-491401) := by decide +kernel
end Knot846
