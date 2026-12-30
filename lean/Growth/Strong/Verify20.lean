import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified9600 : check (rowOK value) 9600 96 = true := by
  decide +kernel

theorem verified9696 : check (rowOK value) 9696 96 = true := by
  decide +kernel

theorem verified9792 : check (rowOK value) 9792 96 = true := by
  decide +kernel

theorem verified9888 : check (rowOK value) 9888 96 = true := by
  decide +kernel

theorem verified9984 : check (rowOK value) 9984 96 = true := by
  decide +kernel


end Growth.Strong
