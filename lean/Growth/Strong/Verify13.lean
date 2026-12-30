import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified6240 : check (rowOK value) 6240 96 = true := by
  decide +kernel

theorem verified6336 : check (rowOK value) 6336 96 = true := by
  decide +kernel

theorem verified6432 : check (rowOK value) 6432 96 = true := by
  decide +kernel

theorem verified6528 : check (rowOK value) 6528 96 = true := by
  decide +kernel

theorem verified6624 : check (rowOK value) 6624 96 = true := by
  decide +kernel


end Growth.Strong
