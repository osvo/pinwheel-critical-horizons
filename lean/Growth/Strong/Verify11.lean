import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified5280 : check (rowOK value) 5280 96 = true := by
  decide +kernel

theorem verified5376 : check (rowOK value) 5376 96 = true := by
  decide +kernel

theorem verified5472 : check (rowOK value) 5472 96 = true := by
  decide +kernel

theorem verified5568 : check (rowOK value) 5568 96 = true := by
  decide +kernel

theorem verified5664 : check (rowOK value) 5664 96 = true := by
  decide +kernel


end Growth.Strong
