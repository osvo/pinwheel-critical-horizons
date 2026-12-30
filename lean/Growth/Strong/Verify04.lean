import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified1920 : check (rowOK value) 1920 96 = true := by
  decide +kernel

theorem verified2016 : check (rowOK value) 2016 96 = true := by
  decide +kernel

theorem verified2112 : check (rowOK value) 2112 96 = true := by
  decide +kernel

theorem verified2208 : check (rowOK value) 2208 96 = true := by
  decide +kernel

theorem verified2304 : check (rowOK value) 2304 96 = true := by
  decide +kernel


end Growth.Strong
