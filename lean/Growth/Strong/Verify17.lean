import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified8160 : check (rowOK value) 8160 96 = true := by
  decide +kernel

theorem verified8256 : check (rowOK value) 8256 96 = true := by
  decide +kernel

theorem verified8352 : check (rowOK value) 8352 96 = true := by
  decide +kernel

theorem verified8448 : check (rowOK value) 8448 96 = true := by
  decide +kernel

theorem verified8544 : check (rowOK value) 8544 96 = true := by
  decide +kernel


end Growth.Strong
