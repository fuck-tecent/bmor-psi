import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Replay043

namespace Independent180
theorem certificate_unsatisfiable (v : ℕ → Bool)
    (h : Rup.Before v finalDatabase 8102) : False := by
  have h000 := replay000_sound v h
  have h001 := replay001_sound v h000
  have h002 := replay002_sound v h001
  have h003 := replay003_sound v h002
  have h004 := replay004_sound v h003
  have h005 := replay005_sound v h004
  have h006 := replay006_sound v h005
  have h007 := replay007_sound v h006
  have h008 := replay008_sound v h007
  have h009 := replay009_sound v h008
  have h010 := replay010_sound v h009
  have h011 := replay011_sound v h010
  have h012 := replay012_sound v h011
  have h013 := replay013_sound v h012
  have h014 := replay014_sound v h013
  have h015 := replay015_sound v h014
  have h016 := replay016_sound v h015
  have h017 := replay017_sound v h016
  have h018 := replay018_sound v h017
  have h019 := replay019_sound v h018
  have h020 := replay020_sound v h019
  have h021 := replay021_sound v h020
  have h022 := replay022_sound v h021
  have h023 := replay023_sound v h022
  have h024 := replay024_sound v h023
  have h025 := replay025_sound v h024
  have h026 := replay026_sound v h025
  have h027 := replay027_sound v h026
  have h028 := replay028_sound v h027
  have h029 := replay029_sound v h028
  have h030 := replay030_sound v h029
  have h031 := replay031_sound v h030
  have h032 := replay032_sound v h031
  have h033 := replay033_sound v h032
  have h034 := replay034_sound v h033
  have h035 := replay035_sound v h034
  have h036 := replay036_sound v h035
  have h037 := replay037_sound v h036
  have h038 := replay038_sound v h037
  have h039 := replay039_sound v h038
  have h040 := replay040_sound v h039
  have h041 := replay041_sound v h040
  have h042 := replay042_sound v h041
  have h043 := replay043_sound v h042
  have he := h043 33628 (by decide)
  have empty : finalDatabase 33628 = [] := by decide
  simp [empty, Rup.ValidClause] at he

end Independent180
