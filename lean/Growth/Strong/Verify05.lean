import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified2400 : check (rowOK value) 2400 96 = true := by
  decide +kernel

theorem verified2496 : check (rowOK value) 2496 96 = true := by
  decide +kernel

theorem verified2592 : check (rowOK value) 2592 96 = true := by
  decide +kernel

theorem verified2688 : check (rowOK value) 2688 96 = true := by
  decide +kernel

theorem verified2784 : check (rowOK value) 2784 96 = true := by
  decide +kernel


end Growth.Strong
