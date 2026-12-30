import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified4320 : check (rowOK value) 4320 96 = true := by
  decide +kernel

theorem verified4416 : check (rowOK value) 4416 96 = true := by
  decide +kernel

theorem verified4512 : check (rowOK value) 4512 96 = true := by
  decide +kernel

theorem verified4608 : check (rowOK value) 4608 96 = true := by
  decide +kernel

theorem verified4704 : check (rowOK value) 4704 96 = true := by
  decide +kernel


end Growth.Strong
