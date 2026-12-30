import Growth.Strong.Rows

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem verified7680 : check (rowOK value) 7680 96 = true := by
  decide +kernel

theorem verified7776 : check (rowOK value) 7776 96 = true := by
  decide +kernel

theorem verified7872 : check (rowOK value) 7872 96 = true := by
  decide +kernel

theorem verified7968 : check (rowOK value) 7968 96 = true := by
  decide +kernel

theorem verified8064 : check (rowOK value) 8064 96 = true := by
  decide +kernel


end Growth.Strong
