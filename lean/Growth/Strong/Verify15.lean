import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified7200 : check (rowOK value) 7200 96 = true := by
  decide +kernel

theorem verified7296 : check (rowOK value) 7296 96 = true := by
  decide +kernel

theorem verified7392 : check (rowOK value) 7392 96 = true := by
  decide +kernel

theorem verified7488 : check (rowOK value) 7488 96 = true := by
  decide +kernel

theorem verified7584 : check (rowOK value) 7584 96 = true := by
  decide +kernel


end Growth.Strong
