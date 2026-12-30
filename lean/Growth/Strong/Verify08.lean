import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified3840 : check (rowOK value) 3840 96 = true := by
  decide +kernel

theorem verified3936 : check (rowOK value) 3936 96 = true := by
  decide +kernel

theorem verified4032 : check (rowOK value) 4032 96 = true := by
  decide +kernel

theorem verified4128 : check (rowOK value) 4128 96 = true := by
  decide +kernel

theorem verified4224 : check (rowOK value) 4224 96 = true := by
  decide +kernel


end Growth.Strong
