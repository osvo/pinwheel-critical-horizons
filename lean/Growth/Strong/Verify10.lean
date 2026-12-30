import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified4800 : check (rowOK value) 4800 96 = true := by
  decide +kernel

theorem verified4896 : check (rowOK value) 4896 96 = true := by
  decide +kernel

theorem verified4992 : check (rowOK value) 4992 96 = true := by
  decide +kernel

theorem verified5088 : check (rowOK value) 5088 96 = true := by
  decide +kernel

theorem verified5184 : check (rowOK value) 5184 96 = true := by
  decide +kernel


end Growth.Strong
