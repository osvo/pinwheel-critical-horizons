import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified480 : check (rowOK value) 480 96 = true := by
  decide +kernel

theorem verified576 : check (rowOK value) 576 96 = true := by
  decide +kernel

theorem verified672 : check (rowOK value) 672 96 = true := by
  decide +kernel

theorem verified768 : check (rowOK value) 768 96 = true := by
  decide +kernel

theorem verified864 : check (rowOK value) 864 96 = true := by
  decide +kernel


end Growth.Strong
