import Growth.Seed.Data

namespace Growth.Seed

theorem run0 : check (test value) 0 630 = true := by
  decide +kernel

theorem run1 : check (test value) 630 630 = true := by
  decide +kernel

theorem run2 : check (test value) 1260 630 = true := by
  decide +kernel

theorem run3 : check (test value) 1890 630 = true := by
  decide +kernel


end Growth.Seed
