import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified10080 : check (rowOK value) 10080 96 = true := by
  decide +kernel

theorem verified10176 : check (rowOK value) 10176 96 = true := by
  decide +kernel

theorem verified10272 : check (rowOK value) 10272 96 = true := by
  decide +kernel

theorem verified10368 : check (rowOK value) 10368 96 = true := by
  decide +kernel

theorem verified10464 : check (rowOK value) 10464 78 = true := by
  decide +kernel


end Growth.Strong
