import Growth.Seed.Check00
import Growth.Seed.Check01
import Growth.Seed.Check02
import Growth.Seed.Check03
import Growth.Seed.Check04
import Growth.Seed.Check05
import Growth.Seed.Check06
import Growth.Seed.Check07
import Growth.Seed.Check08
import Growth.Seed.Check09
import Growth.Seed.Check10
import Growth.Seed.Check11
import Growth.Seed.Check12
import Growth.Seed.Check13
import Growth.Seed.Check14
import Growth.Seed.Check15
import Growth.Seed.Check16
import Growth.Seed.Check17
import Growth.Seed.Check18
import Growth.Seed.Check19
import Growth.Seed.Check20
import Growth.Seed.Check21
import Growth.Seed.Check22
import Growth.Seed.Check23

namespace Growth.Seed

theorem certified : Chart value := by
  refine chart_of_test root_val ?_
  intro s hs
  have h : s/630 < 96 := by omega
  generalize e : s/630 = i at h
  interval_cases i
  · exact checked run0 s (by omega) (by omega)
  · exact checked run1 s (by omega) (by omega)
  · exact checked run2 s (by omega) (by omega)
  · exact checked run3 s (by omega) (by omega)
  · exact checked run4 s (by omega) (by omega)
  · exact checked run5 s (by omega) (by omega)
  · exact checked run6 s (by omega) (by omega)
  · exact checked run7 s (by omega) (by omega)
  · exact checked run8 s (by omega) (by omega)
  · exact checked run9 s (by omega) (by omega)
  · exact checked run10 s (by omega) (by omega)
  · exact checked run11 s (by omega) (by omega)
  · exact checked run12 s (by omega) (by omega)
  · exact checked run13 s (by omega) (by omega)
  · exact checked run14 s (by omega) (by omega)
  · exact checked run15 s (by omega) (by omega)
  · exact checked run16 s (by omega) (by omega)
  · exact checked run17 s (by omega) (by omega)
  · exact checked run18 s (by omega) (by omega)
  · exact checked run19 s (by omega) (by omega)
  · exact checked run20 s (by omega) (by omega)
  · exact checked run21 s (by omega) (by omega)
  · exact checked run22 s (by omega) (by omega)
  · exact checked run23 s (by omega) (by omega)
  · exact checked run24 s (by omega) (by omega)
  · exact checked run25 s (by omega) (by omega)
  · exact checked run26 s (by omega) (by omega)
  · exact checked run27 s (by omega) (by omega)
  · exact checked run28 s (by omega) (by omega)
  · exact checked run29 s (by omega) (by omega)
  · exact checked run30 s (by omega) (by omega)
  · exact checked run31 s (by omega) (by omega)
  · exact checked run32 s (by omega) (by omega)
  · exact checked run33 s (by omega) (by omega)
  · exact checked run34 s (by omega) (by omega)
  · exact checked run35 s (by omega) (by omega)
  · exact checked run36 s (by omega) (by omega)
  · exact checked run37 s (by omega) (by omega)
  · exact checked run38 s (by omega) (by omega)
  · exact checked run39 s (by omega) (by omega)
  · exact checked run40 s (by omega) (by omega)
  · exact checked run41 s (by omega) (by omega)
  · exact checked run42 s (by omega) (by omega)
  · exact checked run43 s (by omega) (by omega)
  · exact checked run44 s (by omega) (by omega)
  · exact checked run45 s (by omega) (by omega)
  · exact checked run46 s (by omega) (by omega)
  · exact checked run47 s (by omega) (by omega)
  · exact checked run48 s (by omega) (by omega)
  · exact checked run49 s (by omega) (by omega)
  · exact checked run50 s (by omega) (by omega)
  · exact checked run51 s (by omega) (by omega)
  · exact checked run52 s (by omega) (by omega)
  · exact checked run53 s (by omega) (by omega)
  · exact checked run54 s (by omega) (by omega)
  · exact checked run55 s (by omega) (by omega)
  · exact checked run56 s (by omega) (by omega)
  · exact checked run57 s (by omega) (by omega)
  · exact checked run58 s (by omega) (by omega)
  · exact checked run59 s (by omega) (by omega)
  · exact checked run60 s (by omega) (by omega)
  · exact checked run61 s (by omega) (by omega)
  · exact checked run62 s (by omega) (by omega)
  · exact checked run63 s (by omega) (by omega)
  · exact checked run64 s (by omega) (by omega)
  · exact checked run65 s (by omega) (by omega)
  · exact checked run66 s (by omega) (by omega)
  · exact checked run67 s (by omega) (by omega)
  · exact checked run68 s (by omega) (by omega)
  · exact checked run69 s (by omega) (by omega)
  · exact checked run70 s (by omega) (by omega)
  · exact checked run71 s (by omega) (by omega)
  · exact checked run72 s (by omega) (by omega)
  · exact checked run73 s (by omega) (by omega)
  · exact checked run74 s (by omega) (by omega)
  · exact checked run75 s (by omega) (by omega)
  · exact checked run76 s (by omega) (by omega)
  · exact checked run77 s (by omega) (by omega)
  · exact checked run78 s (by omega) (by omega)
  · exact checked run79 s (by omega) (by omega)
  · exact checked run80 s (by omega) (by omega)
  · exact checked run81 s (by omega) (by omega)
  · exact checked run82 s (by omega) (by omega)
  · exact checked run83 s (by omega) (by omega)
  · exact checked run84 s (by omega) (by omega)
  · exact checked run85 s (by omega) (by omega)
  · exact checked run86 s (by omega) (by omega)
  · exact checked run87 s (by omega) (by omega)
  · exact checked run88 s (by omega) (by omega)
  · exact checked run89 s (by omega) (by omega)
  · exact checked run90 s (by omega) (by omega)
  · exact checked run91 s (by omega) (by omega)
  · exact checked run92 s (by omega) (by omega)
  · exact checked run93 s (by omega) (by omega)
  · exact checked run94 s (by omega) (by omega)
  · exact checked run95 s (by omega) (by omega)

end Growth.Seed
