import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified9120 : check (rowOK value) 9120 96 = true := by
  decide +kernel

theorem verified9216 : check (rowOK value) 9216 96 = true := by
  decide +kernel

theorem verified9312 : check (rowOK value) 9312 96 = true := by
  decide +kernel

theorem verified9408 : check (rowOK value) 9408 96 = true := by
  decide +kernel

theorem verified9504 : check (rowOK value) 9504 96 = true := by
  decide +kernel


end Growth.Strong
