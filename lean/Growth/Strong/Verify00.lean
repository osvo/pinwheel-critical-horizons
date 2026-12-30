import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified0 : check (rowOK value) 0 96 = true := by
  decide +kernel

theorem verified96 : check (rowOK value) 96 96 = true := by
  decide +kernel

theorem verified192 : check (rowOK value) 192 96 = true := by
  decide +kernel

theorem verified288 : check (rowOK value) 288 96 = true := by
  decide +kernel

theorem verified384 : check (rowOK value) 384 96 = true := by
  decide +kernel


end Growth.Strong
