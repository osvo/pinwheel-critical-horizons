import Growth.Strong.Verify00
import Growth.Strong.Verify01
import Growth.Strong.Verify02
import Growth.Strong.Verify03
import Growth.Strong.Verify04
import Growth.Strong.Verify05
import Growth.Strong.Verify06
import Growth.Strong.Verify07
import Growth.Strong.Verify08
import Growth.Strong.Verify09
import Growth.Strong.Verify10
import Growth.Strong.Verify11
import Growth.Strong.Verify12
import Growth.Strong.Verify13
import Growth.Strong.Verify14
import Growth.Strong.Verify15
import Growth.Strong.Verify16
import Growth.Strong.Verify17
import Growth.Strong.Verify18
import Growth.Strong.Verify19
import Growth.Strong.Verify20
import Growth.Strong.Verify21

namespace Growth.Strong

open Growth.Seed (check checked)

set_option maxHeartbeats 3000000

theorem certificate : Chart value := by
  refine ⟨start_score,start_free,?_⟩
  intro s hs
  unfold limit at hs
  have h : s/96 < 110 := by omega
  generalize e : s/96 = i at h
  interval_cases i
  · exact checked verified0 s (by omega) (by omega)
  · exact checked verified96 s (by omega) (by omega)
  · exact checked verified192 s (by omega) (by omega)
  · exact checked verified288 s (by omega) (by omega)
  · exact checked verified384 s (by omega) (by omega)
  · exact checked verified480 s (by omega) (by omega)
  · exact checked verified576 s (by omega) (by omega)
  · exact checked verified672 s (by omega) (by omega)
  · exact checked verified768 s (by omega) (by omega)
  · exact checked verified864 s (by omega) (by omega)
  · exact checked verified960 s (by omega) (by omega)
  · exact checked verified1056 s (by omega) (by omega)
  · exact checked verified1152 s (by omega) (by omega)
  · exact checked verified1248 s (by omega) (by omega)
  · exact checked verified1344 s (by omega) (by omega)
  · exact checked verified1440 s (by omega) (by omega)
  · exact checked verified1536 s (by omega) (by omega)
  · exact checked verified1632 s (by omega) (by omega)
  · exact checked verified1728 s (by omega) (by omega)
  · exact checked verified1824 s (by omega) (by omega)
  · exact checked verified1920 s (by omega) (by omega)
  · exact checked verified2016 s (by omega) (by omega)
  · exact checked verified2112 s (by omega) (by omega)
  · exact checked verified2208 s (by omega) (by omega)
  · exact checked verified2304 s (by omega) (by omega)
  · exact checked verified2400 s (by omega) (by omega)
  · exact checked verified2496 s (by omega) (by omega)
  · exact checked verified2592 s (by omega) (by omega)
  · exact checked verified2688 s (by omega) (by omega)
  · exact checked verified2784 s (by omega) (by omega)
  · exact checked verified2880 s (by omega) (by omega)
  · exact checked verified2976 s (by omega) (by omega)
  · exact checked verified3072 s (by omega) (by omega)
  · exact checked verified3168 s (by omega) (by omega)
  · exact checked verified3264 s (by omega) (by omega)
  · exact checked verified3360 s (by omega) (by omega)
  · exact checked verified3456 s (by omega) (by omega)
  · exact checked verified3552 s (by omega) (by omega)
  · exact checked verified3648 s (by omega) (by omega)
  · exact checked verified3744 s (by omega) (by omega)
  · exact checked verified3840 s (by omega) (by omega)
  · exact checked verified3936 s (by omega) (by omega)
  · exact checked verified4032 s (by omega) (by omega)
  · exact checked verified4128 s (by omega) (by omega)
  · exact checked verified4224 s (by omega) (by omega)
  · exact checked verified4320 s (by omega) (by omega)
  · exact checked verified4416 s (by omega) (by omega)
  · exact checked verified4512 s (by omega) (by omega)
  · exact checked verified4608 s (by omega) (by omega)
  · exact checked verified4704 s (by omega) (by omega)
  · exact checked verified4800 s (by omega) (by omega)
  · exact checked verified4896 s (by omega) (by omega)
  · exact checked verified4992 s (by omega) (by omega)
  · exact checked verified5088 s (by omega) (by omega)
  · exact checked verified5184 s (by omega) (by omega)
  · exact checked verified5280 s (by omega) (by omega)
  · exact checked verified5376 s (by omega) (by omega)
  · exact checked verified5472 s (by omega) (by omega)
  · exact checked verified5568 s (by omega) (by omega)
  · exact checked verified5664 s (by omega) (by omega)
  · exact checked verified5760 s (by omega) (by omega)
  · exact checked verified5856 s (by omega) (by omega)
  · exact checked verified5952 s (by omega) (by omega)
  · exact checked verified6048 s (by omega) (by omega)
  · exact checked verified6144 s (by omega) (by omega)
  · exact checked verified6240 s (by omega) (by omega)
  · exact checked verified6336 s (by omega) (by omega)
  · exact checked verified6432 s (by omega) (by omega)
  · exact checked verified6528 s (by omega) (by omega)
  · exact checked verified6624 s (by omega) (by omega)
  · exact checked verified6720 s (by omega) (by omega)
  · exact checked verified6816 s (by omega) (by omega)
  · exact checked verified6912 s (by omega) (by omega)
  · exact checked verified7008 s (by omega) (by omega)
  · exact checked verified7104 s (by omega) (by omega)
  · exact checked verified7200 s (by omega) (by omega)
  · exact checked verified7296 s (by omega) (by omega)
  · exact checked verified7392 s (by omega) (by omega)
  · exact checked verified7488 s (by omega) (by omega)
  · exact checked verified7584 s (by omega) (by omega)
  · exact checked verified7680 s (by omega) (by omega)
  · exact checked verified7776 s (by omega) (by omega)
  · exact checked verified7872 s (by omega) (by omega)
  · exact checked verified7968 s (by omega) (by omega)
  · exact checked verified8064 s (by omega) (by omega)
  · exact checked verified8160 s (by omega) (by omega)
  · exact checked verified8256 s (by omega) (by omega)
  · exact checked verified8352 s (by omega) (by omega)
  · exact checked verified8448 s (by omega) (by omega)
  · exact checked verified8544 s (by omega) (by omega)
  · exact checked verified8640 s (by omega) (by omega)
  · exact checked verified8736 s (by omega) (by omega)
  · exact checked verified8832 s (by omega) (by omega)
  · exact checked verified8928 s (by omega) (by omega)
  · exact checked verified9024 s (by omega) (by omega)
  · exact checked verified9120 s (by omega) (by omega)
  · exact checked verified9216 s (by omega) (by omega)
  · exact checked verified9312 s (by omega) (by omega)
  · exact checked verified9408 s (by omega) (by omega)
  · exact checked verified9504 s (by omega) (by omega)
  · exact checked verified9600 s (by omega) (by omega)
  · exact checked verified9696 s (by omega) (by omega)
  · exact checked verified9792 s (by omega) (by omega)
  · exact checked verified9888 s (by omega) (by omega)
  · exact checked verified9984 s (by omega) (by omega)
  · exact checked verified10080 s (by omega) (by omega)
  · exact checked verified10176 s (by omega) (by omega)
  · exact checked verified10272 s (by omega) (by omega)
  · exact checked verified10368 s (by omega) (by omega)
  · exact checked verified10464 s (by omega) (by omega)

end Growth.Strong
