import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified2880 : check (rowOK value) 2880 96 = true := by
  decide +kernel

theorem verified2976 : check (rowOK value) 2976 96 = true := by
  decide +kernel

theorem verified3072 : check (rowOK value) 3072 96 = true := by
  decide +kernel

theorem verified3168 : check (rowOK value) 3168 96 = true := by
  decide +kernel

theorem verified3264 : check (rowOK value) 3264 96 = true := by
  decide +kernel


end Growth.Strong
