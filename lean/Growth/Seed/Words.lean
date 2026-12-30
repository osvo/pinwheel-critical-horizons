import Growth.Seed.Traces

namespace Growth.Seed

def representative (n : ℕ) : ℕ :=
  if n < 3 then
    if n < 1 then
      44115
    else
      if n < 2 then
        38439
      else
        33394
  else
    if n < 5 then
      if n < 4 then
        27780
      else
        21915
    else
      if n < 6 then
        16771
      else
        11004

def digits (n : ℕ) : ℕ :=
  if n < 24 then
    if n < 12 then
      if n < 6 then
        if n < 3 then
          if n < 1 then
            30743861286470299977345
          else
            if n < 2 then
              233805620049865044166273
            else
              1832916970311598654654081
        else
          if n < 4 then
            15131100986072519576422017
          else
            if n < 5 then
              123922028539371612481291905
            else
              936332575532419950702528129
      else
        if n < 9 then
          if n < 7 then
            7590260286691338928285320833
          else
            if n < 8 then
              3842982660808787497168
            else
              29225702506233130520784
        else
          if n < 10 then
            229114621288949831831760
          else
            if n < 11 then
              1891387623259064947052752
            else
              15490253567421451560161488
    else
      if n < 18 then
        if n < 15 then
          if n < 13 then
            117041571941552493837816016
          else
            if n < 14 then
              948782535836417366035665104
            else
              480372832601098552002
        else
          if n < 16 then
            3653212813279141429954
          else
            if n < 17 then
              28639327661118729093826
            else
              236423452907383118496450
      else
        if n < 21 then
          if n < 19 then
            1936281695927681445135042
          else
            if n < 20 then
              14630196492694061729841858
            else
              118597816979552170754572994
        else
          if n < 22 then
            60046604075137319000
          else
            if n < 23 then
              456651601659892678744
            else
              3579915957639841136728
  else
    if n < 36 then
      if n < 30 then
        if n < 27 then
          if n < 25 then
            29552931613422889812056
          else
            if n < 26 then
              242035211990960180641880
            else
              1828774561586757716230232
        else
          if n < 28 then
            14824727122444021344321624
          else
            if n < 29 then
              7505825509392163080
            else
              57081450207486583048
      else
        if n < 33 then
          if n < 31 then
            447489494704980140296
          else
            if n < 32 then
              3694116451677861224712
            else
              30254401498870022578440
        else
          if n < 34 then
            228596820198344714526984
          else
            if n < 35 then
              1853090890305502668038408
            else
              938228188674020609
    else
      if n < 42 then
        if n < 39 then
          if n < 37 then
            7135181275935823105
          else
            if n < 38 then
              55936186838122517761
            else
              461764556459732653313
        else
          if n < 40 then
            3781800187358752822529
          else
            if n < 41 then
              28574602524793089316097
            else
              231636361288187833505025
      else
        if n < 45 then
          if n < 43 then
            117278523584252576
          else
            if n < 44 then
              891897659491977888
            else
              6992023354765314720
        else
          if n < 47 then
            if n < 46 then
              57720569557466581664
            else
              472725023419844102816
          else
            if n < 48 then
              3571825315599136164512
            else
              28954545161023479188128

def transitions (p q : ℕ) := digits (7*p+q)

theorem verified_paths : Templates representative transitions := by
  intro p q hp hq
  interval_cases p <;> interval_cases q <;> decide +kernel

end Growth.Seed
