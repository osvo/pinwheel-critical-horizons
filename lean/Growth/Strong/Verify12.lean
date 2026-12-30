import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified5760 : check (rowOK value) 5760 96 = true := by
  decide +kernel

theorem verified5856 : check (rowOK value) 5856 96 = true := by
  decide +kernel

theorem verified5952 : check (rowOK value) 5952 96 = true := by
  decide +kernel

theorem verified6048 : check (rowOK value) 6048 96 = true := by
  decide +kernel

theorem verified6144 : check (rowOK value) 6144 96 = true := by
  decide +kernel


end Growth.Strong
