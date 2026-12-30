import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified1440 : check (rowOK value) 1440 96 = true := by
  decide +kernel

theorem verified1536 : check (rowOK value) 1536 96 = true := by
  decide +kernel

theorem verified1632 : check (rowOK value) 1632 96 = true := by
  decide +kernel

theorem verified1728 : check (rowOK value) 1728 96 = true := by
  decide +kernel

theorem verified1824 : check (rowOK value) 1824 96 = true := by
  decide +kernel


end Growth.Strong
