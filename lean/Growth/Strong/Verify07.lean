import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified3360 : check (rowOK value) 3360 96 = true := by
  decide +kernel

theorem verified3456 : check (rowOK value) 3456 96 = true := by
  decide +kernel

theorem verified3552 : check (rowOK value) 3552 96 = true := by
  decide +kernel

theorem verified3648 : check (rowOK value) 3648 96 = true := by
  decide +kernel

theorem verified3744 : check (rowOK value) 3744 96 = true := by
  decide +kernel


end Growth.Strong
