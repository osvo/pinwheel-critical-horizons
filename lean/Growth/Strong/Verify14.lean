import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified6720 : check (rowOK value) 6720 96 = true := by
  decide +kernel

theorem verified6816 : check (rowOK value) 6816 96 = true := by
  decide +kernel

theorem verified6912 : check (rowOK value) 6912 96 = true := by
  decide +kernel

theorem verified7008 : check (rowOK value) 7008 96 = true := by
  decide +kernel

theorem verified7104 : check (rowOK value) 7104 96 = true := by
  decide +kernel


end Growth.Strong
