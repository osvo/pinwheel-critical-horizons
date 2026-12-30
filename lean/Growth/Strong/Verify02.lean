import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified960 : check (rowOK value) 960 96 = true := by
  decide +kernel

theorem verified1056 : check (rowOK value) 1056 96 = true := by
  decide +kernel

theorem verified1152 : check (rowOK value) 1152 96 = true := by
  decide +kernel

theorem verified1248 : check (rowOK value) 1248 96 = true := by
  decide +kernel

theorem verified1344 : check (rowOK value) 1344 96 = true := by
  decide +kernel


end Growth.Strong
