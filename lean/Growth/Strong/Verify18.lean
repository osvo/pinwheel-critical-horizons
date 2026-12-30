import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified8640 : check (rowOK value) 8640 96 = true := by
  decide +kernel

theorem verified8736 : check (rowOK value) 8736 96 = true := by
  decide +kernel

theorem verified8832 : check (rowOK value) 8832 96 = true := by
  decide +kernel

theorem verified8928 : check (rowOK value) 8928 96 = true := by
  decide +kernel

theorem verified9024 : check (rowOK value) 9024 96 = true := by
  decide +kernel


end Growth.Strong
