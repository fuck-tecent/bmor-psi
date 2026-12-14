import Mathlib.Tactic.Primality
namespace Rolled13Anchors
theorem cert317197 : Nat.Prime 317197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 89] }])

theorem cert35897 : Nat.Prime 35897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 641] }])

theorem cert4164053 : Nat.Prime 4164053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 35897] }]) [cert35897]

theorem cert3999999999966318811 : Nat.Prime 3999999999966318811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 11, 19, 23, 317197, 4164053] }]) [cert317197, cert4164053]

theorem cert11689 : Nat.Prime 11689 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 487] }])

theorem cert2221 : Nat.Prime 2221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37] }])

theorem cert35537 : Nat.Prime 35537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2221] }]) [cert2221]

theorem cert213223 : Nat.Prime 213223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 35537] }]) [cert35537]

theorem cert2759694115481 : Nat.Prime 2759694115481 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 491, 659, 213223] }]) [cert213223]

theorem cert64516129031714819 : Nat.Prime 64516129031714819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11689, 2759694115481] }]) [cert11689, cert2759694115481]

theorem cert3999999999966318779 : Nat.Prime 3999999999966318779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 64516129031714819] }]) [cert64516129031714819]

theorem cert40231 : Nat.Prime 40231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 149] }])

theorem cert1689703 : Nat.Prime 1689703 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 40231] }]) [cert40231]

theorem cert12409 : Nat.Prime 12409 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 47] }])

theorem cert22832561 : Nat.Prime 22832561 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 23, 12409] }]) [cert12409]

theorem cert410986099 : Nat.Prime 410986099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 22832561] }]) [cert22832561]

theorem cert3999999999966318721 : Nat.Prime 3999999999966318721 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 1689703, 410986099] }]) [cert1689703, cert410986099]

theorem cert835979 : Nat.Prime 835979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 13, 37, 79] }])

theorem cert25079371 : Nat.Prime 25079371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 835979] }]) [cert835979]

theorem cert4965715459 : Nat.Prime 4965715459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 25079371] }]) [cert25079371]

theorem cert51216389244127 : Nat.Prime 51216389244127 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 191, 4965715459] }]) [cert4965715459]

theorem cert3999999999966318701 : Nat.Prime 3999999999966318701 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 71, 51216389244127] }]) [cert51216389244127]

theorem cert1627 : Nat.Prime 1627 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 271] }])

theorem cert143177 : Nat.Prime 143177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 1627] }]) [cert1627]

theorem cert3436249 : Nat.Prime 3436249 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 143177] }]) [cert143177]

theorem cert453584869 : Nat.Prime 453584869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 3436249] }]) [cert3436249]

theorem cert8393134415977 : Nat.Prime 8393134415977 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 257, 453584869] }]) [cert453584869]

theorem cert3999999999966318661 : Nat.Prime 3999999999966318661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 47, 8393134415977] }]) [cert8393134415977]

theorem cert5573 : Nat.Prime 5573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 199] }])

theorem cert446462911 : Nat.Prime 446462911 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 71, 109, 641] }])

theorem cert18888059912767 : Nat.Prime 18888059912767 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 11, 641, 446462911] }]) [cert446462911]

theorem cert3999999999966318659 : Nat.Prime 3999999999966318659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 5573, 18888059912767] }]) [cert5573, cert18888059912767]

theorem cert8807 : Nat.Prime 8807 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 17, 37] }])

theorem cert2897 : Nat.Prime 2897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 181] }])

theorem cert562019 : Nat.Prime 562019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 97, 2897] }]) [cert2897]

theorem cert950570342197319 : Nat.Prime 950570342197319 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 131, 733, 8807, 562019] }]) [cert8807, cert562019]

theorem cert3999999999966318353 : Nat.Prime 3999999999966318353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 263, 950570342197319] }]) [cert950570342197319]

theorem cert3257 : Nat.Prime 3257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 37] }])

theorem cert1836949 : Nat.Prime 1836949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47, 3257] }]) [cert3257]

theorem cert1109 : Nat.Prime 1109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 277] }])

theorem cert2791 : Nat.Prime 2791 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 31] }])

theorem cert544380927283 : Nat.Prime 544380927283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1109, 2791, 3257] }]) [cert1109, cert2791, cert3257]

theorem cert3999999999966318269 : Nat.Prime 3999999999966318269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1836949, 544380927283] }]) [cert1836949, cert544380927283]

theorem cert48121 : Nat.Prime 48121 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 401] }])

theorem cert27017 : Nat.Prime 27017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 307] }])

theorem cert2269429 : Nat.Prime 2269429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 27017] }]) [cert27017]

theorem cert3999999999966318217 : Nat.Prime 3999999999966318217 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 103, 449, 48121, 2269429] }]) [cert48121, cert2269429]

theorem cert2113 : Nat.Prime 2113 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11] }])

theorem cert71843 : Nat.Prime 71843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 2113] }]) [cert2113]

theorem cert4409 : Nat.Prime 4409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 29] }])

theorem cert6648773 : Nat.Prime 6648773 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 29, 4409] }]) [cert4409]

theorem cert13297547 : Nat.Prime 13297547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6648773] }]) [cert6648773]

theorem cert3999999999966318211 : Nat.Prime 3999999999966318211 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 233, 599, 71843, 13297547] }]) [cert71843, cert13297547]

theorem cert2473 : Nat.Prime 2473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 103] }])

theorem cert430543 : Nat.Prime 430543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 17, 67] }])

theorem cert4258931357 : Nat.Prime 4258931357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2473, 430543] }]) [cert2473, cert430543]

theorem cert3999999999966318181 : Nat.Prime 3999999999966318181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 17, 163, 269, 4258931357] }]) [cert4258931357]

theorem cert2969 : Nat.Prime 2969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 53] }])

theorem cert14621 : Nat.Prime 14621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 43] }])

theorem cert29243 : Nat.Prime 29243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 14621] }]) [cert14621]

theorem cert203809 : Nat.Prime 203809 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 11, 193] }])

theorem cert3999999999966318151 : Nat.Prime 3999999999966318151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 137, 2969, 29243, 203809] }]) [cert2969, cert29243, cert203809]

theorem cert354553 : Nat.Prime 354553 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 17, 79] }])

theorem cert2127319 : Nat.Prime 2127319 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 354553] }]) [cert354553]

theorem cert3571 : Nat.Prime 3571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 17] }])

theorem cert516223 : Nat.Prime 516223 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 17, 241] }])

theorem cert18434323331 : Nat.Prime 18434323331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 3571, 516223] }]) [cert3571, cert516223]

theorem cert3999999999966318079 : Nat.Prime 3999999999966318079 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 2127319, 18434323331] }]) [cert2127319, cert18434323331]

theorem cert7151 : Nat.Prime 7151 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 13] }])

theorem cert4831 : Nat.Prime 4831 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 23] }])

theorem cert173917 : Nat.Prime 173917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4831] }]) [cert4831]

theorem cert116531 : Nat.Prime 116531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 43, 271] }])

theorem cert699187 : Nat.Prime 699187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 116531] }]) [cert116531]

theorem cert321626021 : Nat.Prime 321626021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 23, 699187] }]) [cert699187]

theorem cert3999999999966318071 : Nat.Prime 3999999999966318071 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 7151, 173917, 321626021] }]) [cert7151, cert173917, cert321626021]

theorem cert1031 : Nat.Prime 1031 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 103] }])

theorem cert61231 : Nat.Prime 61231 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13, 157] }])

theorem cert4889 : Nat.Prime 4889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 47] }])

theorem cert88003 : Nat.Prime 88003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4889] }]) [cert4889]

theorem cert215540467721 : Nat.Prime 215540467721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 61231, 88003] }]) [cert61231, cert88003]

theorem cert3999999999966318001 : Nat.Prime 3999999999966318001 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 1031, 215540467721] }]) [cert1031, cert215540467721]

theorem cert1721 : Nat.Prime 1721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 43] }])

theorem cert309521 : Nat.Prime 309521 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 53, 73] }])

theorem cert1181 : Nat.Prime 1181 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 59] }])

theorem cert469319953 : Nat.Prime 469319953 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 17, 487, 1181] }]) [cert1181]

theorem cert3999999999966317969 : Nat.Prime 3999999999966317969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1721, 309521, 469319953] }]) [cert1721, cert309521, cert469319953]

theorem cert219763 : Nat.Prime 219763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 421] }])

theorem cert2197631 : Nat.Prime 2197631 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 219763] }]) [cert219763]

theorem cert17581049 : Nat.Prime 17581049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2197631] }]) [cert2197631]

theorem cert140443 : Nat.Prime 140443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 89, 263] }])

theorem cert5055949 : Nat.Prime 5055949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 140443] }]) [cert140443]

theorem cert50559491 : Nat.Prime 50559491 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 5055949] }]) [cert5055949]

theorem cert4550354191 : Nat.Prime 4550354191 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 50559491] }]) [cert50559491]

theorem cert3999999999966317951 : Nat.Prime 3999999999966317951 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 17581049, 4550354191] }]) [cert17581049, cert4550354191]

theorem cert1543 : Nat.Prime 1543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 257] }])

theorem cert3851 : Nat.Prime 3851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 11] }])

theorem cert7703 : Nat.Prime 7703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3851] }]) [cert3851]

theorem cert2609 : Nat.Prime 2609 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 163] }])

theorem cert81922601 : Nat.Prime 81922601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 157, 2609] }]) [cert2609]

theorem cert3999999999966317933 : Nat.Prime 3999999999966317933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 79, 1543, 7703, 81922601] }]) [cert1543, cert7703, cert81922601]

theorem cert1451 : Nat.Prime 1451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29] }])

theorem cert98669 : Nat.Prime 98669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 1451] }]) [cert1451]

theorem cert11971 : Nat.Prime 11971 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7, 19] }])

theorem cert933739 : Nat.Prime 933739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 11971] }]) [cert11971]

theorem cert3734957 : Nat.Prime 3734957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 933739] }]) [cert933739]

theorem cert2732240437135463 : Nat.Prime 2732240437135463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 337, 98669, 3734957] }]) [cert98669, cert3734957]

theorem cert3999999999966317833 : Nat.Prime 3999999999966317833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 61, 2732240437135463] }]) [cert2732240437135463]

theorem cert1567 : Nat.Prime 1567 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29] }])

theorem cert5861 : Nat.Prime 5861 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 293] }])

theorem cert29150609539 : Nat.Prime 29150609539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 1567, 5861] }]) [cert1567, cert5861]

theorem cert19999999999831589 : Nat.Prime 19999999999831589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 31, 503, 29150609539] }]) [cert29150609539]

theorem cert3999999999966317801 : Nat.Prime 3999999999966317801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19999999999831589] }]) [cert19999999999831589]

theorem cert2677 : Nat.Prime 2677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 223] }])

theorem cert31051 : Nat.Prime 31051 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 23] }])

theorem cert61178915873 : Nat.Prime 61178915873 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 2677, 31051] }]) [cert2677, cert31051]

theorem cert3999999999966317747 : Nat.Prime 3999999999966317747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 271, 907, 61178915873] }]) [cert61178915873]

theorem cert9403 : Nat.Prime 9403 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1567] }]) [cert1567]

theorem cert282091 : Nat.Prime 282091 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 9403] }]) [cert9403]

theorem cert2129 : Nat.Prime 2129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 19] }])

theorem cert2043841 : Nat.Prime 2043841 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 2129] }]) [cert2129]

theorem cert3999999999966317731 : Nat.Prime 3999999999966317731 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 157, 491, 282091, 2043841] }]) [cert282091, cert2043841]

theorem cert339071 : Nat.Prime 339071 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 41, 827] }])

theorem cert333222703393 : Nat.Prime 333222703393 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29, 353, 339071] }]) [cert339071]

theorem cert3999999999966317713 : Nat.Prime 3999999999966317713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 751, 333222703393] }]) [cert333222703393]

theorem cert3359 : Nat.Prime 3359 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 23, 73] }])

theorem cert67181 : Nat.Prime 67181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 3359] }]) [cert3359]

theorem cert3762137 : Nat.Prime 3762137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 67181] }]) [cert67181]

theorem cert3967 : Nat.Prime 3967 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 661] }])

theorem cert9739 : Nat.Prime 9739 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 541] }])

theorem cert1675109 : Nat.Prime 1675109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 9739] }]) [cert9739]

theorem cert3350219 : Nat.Prime 3350219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1675109] }]) [cert1675109]

theorem cert26580637547 : Nat.Prime 26580637547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3967, 3350219] }]) [cert3967, cert3350219]

theorem cert3999999999966317561 : Nat.Prime 3999999999966317561 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 3762137, 26580637547] }]) [cert3762137, cert26580637547]

theorem cert7993 : Nat.Prime 7993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37] }])

theorem cert31492421 : Nat.Prime 31492421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 197, 7993] }]) [cert7993]

theorem cert24137 : Nat.Prime 24137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 431] }])

theorem cert529227863 : Nat.Prime 529227863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 577, 24137] }]) [cert24137]

theorem cert3999999999966317521 : Nat.Prime 3999999999966317521 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 31492421, 529227863] }]) [cert31492421, cert529227863]

theorem cert1429 : Nat.Prime 1429 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 17] }])

theorem cert13009 : Nat.Prime 13009 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 271] }])

theorem cert20773 : Nat.Prime 20773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 577] }])

theorem cert12971325937 : Nat.Prime 12971325937 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13009, 20773] }]) [cert13009, cert20773]

theorem cert3999999999966317509 : Nat.Prime 3999999999966317509 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 367, 1429, 12971325937] }]) [cert1429, cert12971325937]

theorem cert2591 : Nat.Prime 2591 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 37] }])

theorem cert31481 : Nat.Prime 31481 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 787] }])

theorem cert2531 : Nat.Prime 2531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 23] }])

theorem cert75931 : Nat.Prime 75931 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 2531] }]) [cert2531]

theorem cert7147247594891 : Nat.Prime 7147247594891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 23, 31481, 75931] }]) [cert31481, cert75931]

theorem cert3999999999966317497 : Nat.Prime 3999999999966317497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2591, 7147247594891] }]) [cert2591, cert7147247594891]

theorem cert116329 : Nat.Prime 116329 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 37, 131] }])

theorem cert228751 : Nat.Prime 228751 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 61] }])

theorem cert3999999999966317491 : Nat.Prime 3999999999966317491 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 13, 37, 947, 116329, 228751] }]) [cert116329, cert228751]

theorem cert2982673 : Nat.Prime 2982673 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 11, 269] }])

theorem cert6603638023 : Nat.Prime 6603638023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41, 2982673] }]) [cert2982673]

theorem cert26414552093 : Nat.Prime 26414552093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6603638023] }]) [cert6603638023]

theorem cert52829104187 : Nat.Prime 52829104187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 26414552093] }]) [cert26414552093]

theorem cert41946308724479 : Nat.Prime 41946308724479 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 397, 52829104187] }]) [cert52829104187]

theorem cert3999999999966317441 : Nat.Prime 3999999999966317441 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 149, 41946308724479] }]) [cert41946308724479]

theorem cert3329 : Nat.Prime 3329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13] }])

theorem cert3262421 : Nat.Prime 3262421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 3329] }]) [cert3329]

theorem cert28351 : Nat.Prime 28351 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7] }])

theorem cert17294111 : Nat.Prime 17294111 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 61, 28351] }]) [cert28351]

theorem cert34588223 : Nat.Prime 34588223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17294111] }]) [cert17294111]

theorem cert4739336492851087 : Nat.Prime 4739336492851087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 3262421, 34588223] }]) [cert3262421, cert34588223]

theorem cert3999999999966317429 : Nat.Prime 3999999999966317429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 211, 4739336492851087] }]) [cert4739336492851087]

theorem cert1801 : Nat.Prime 1801 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert3217 : Nat.Prime 3217 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 67] }])

theorem cert58049 : Nat.Prime 58049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 907] }])

theorem cert21662261429 : Nat.Prime 21662261429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 3217, 58049] }]) [cert3217, cert58049]

theorem cert1248439450676129 : Nat.Prime 1248439450676129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1801, 21662261429] }]) [cert1801, cert21662261429]

theorem cert3999999999966317317 : Nat.Prime 3999999999966317317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 89, 1248439450676129] }]) [cert1248439450676129]

theorem cert2347451 : Nat.Prime 2347451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 19, 353] }])

theorem cert4694903 : Nat.Prime 4694903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2347451] }]) [cert2347451]

theorem cert47041 : Nat.Prime 47041 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 5, 7] }])

theorem cert110075941 : Nat.Prime 110075941 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5, 13, 47041] }]) [cert47041]

theorem cert3100775193772339 : Nat.Prime 3100775193772339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4694903, 110075941] }]) [cert4694903, cert110075941]

theorem cert3999999999966317311 : Nat.Prime 3999999999966317311 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 43, 3100775193772339] }]) [cert3100775193772339]

theorem cert10837 : Nat.Prime 10837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 43] }])

theorem cert1235419 : Nat.Prime 1235419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 10837] }]) [cert10837]

theorem cert14096130791 : Nat.Prime 14096130791 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 163, 1235419] }]) [cert1235419]

theorem cert3999999999966317293 : Nat.Prime 3999999999966317293 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 23, 29, 293, 14096130791] }]) [cert14096130791]

theorem cert53047 : Nat.Prime 53047 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 421] }])

theorem cert273643 : Nat.Prime 273643 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59, 773] }])

theorem cert1094573 : Nat.Prime 1094573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 273643] }]) [cert273643]

theorem cert62627 : Nat.Prime 62627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 173, 181] }])

theorem cert3131351 : Nat.Prime 3131351 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 62627] }]) [cert62627]

theorem cert3999999999966317183 : Nat.Prime 3999999999966317183 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 53047, 1094573, 3131351] }]) [cert53047, cert1094573, cert3131351]

theorem cert1019 : Nat.Prime 1019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509] }])

theorem cert73369 : Nat.Prime 73369 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 1019] }]) [cert1019]

theorem cert2141 : Nat.Prime 2141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 107] }])

theorem cert7121 : Nat.Prime 7121 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 89] }])

theorem cert426889709 : Nat.Prime 426889709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 2141, 7121] }]) [cert2141, cert7121]

theorem cert3999999999966317153 : Nat.Prime 3999999999966317153 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 307, 73369, 426889709] }]) [cert73369, cert426889709]

theorem cert6521 : Nat.Prime 6521 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 163] }])

theorem cert6163 : Nat.Prime 6163 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 79] }])

theorem cert36979 : Nat.Prime 36979 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 6163] }]) [cert6163]

theorem cert443749 : Nat.Prime 443749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 36979] }]) [cert36979]

theorem cert2557 : Nat.Prime 2557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 71] }])

theorem cert271043 : Nat.Prime 271043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 2557] }]) [cert2557]

theorem cert13552151 : Nat.Prime 13552151 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 271043] }]) [cert271043]

theorem cert3999999999966317059 : Nat.Prime 3999999999966317059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 6521, 443749, 13552151] }]) [cert6521, cert443749, cert13552151]

theorem cert240041 : Nat.Prime 240041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 353] }])

theorem cert1963055299 : Nat.Prime 1963055299 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 47, 240041] }]) [cert240041]

theorem cert7852221197 : Nat.Prime 7852221197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1963055299] }]) [cert1963055299]

theorem cert1570444239401 : Nat.Prime 1570444239401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7852221197] }]) [cert7852221197]

theorem cert3999999999966317051 : Nat.Prime 3999999999966317051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 421, 1570444239401] }]) [cert1570444239401]

theorem cert21491 : Nat.Prime 21491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 307] }])

theorem cert257893 : Nat.Prime 257893 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 21491] }]) [cert21491]

theorem cert20731 : Nat.Prime 20731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 691] }])

theorem cert31729 : Nat.Prime 31729 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 661] }])

theorem cert59199650911 : Nat.Prime 59199650911 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 20731, 31729] }]) [cert20731, cert31729]

theorem cert3999999999966317027 : Nat.Prime 3999999999966317027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 131, 257893, 59199650911] }]) [cert257893, cert59199650911]

theorem cert4021 : Nat.Prime 4021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 67] }])

theorem cert72379 : Nat.Prime 72379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4021] }]) [cert4021]

theorem cert5211289 : Nat.Prime 5211289 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 72379] }]) [cert72379]

theorem cert4731043 : Nat.Prime 4731043 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37, 101, 211] }])

theorem cert9840569441 : Nat.Prime 9840569441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 4731043] }]) [cert4731043]

theorem cert3999999999966317023 : Nat.Prime 3999999999966317023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 5211289, 9840569441] }]) [cert5211289, cert9840569441]

theorem cert6553 : Nat.Prime 6553 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 13] }])

theorem cert104849 : Nat.Prime 104849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 6553] }]) [cert6553]

theorem cert1467887 : Nat.Prime 1467887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 104849] }]) [cert104849]

theorem cert1489 : Nat.Prime 1489 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 31] }])

theorem cert1134619 : Nat.Prime 1134619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 127, 1489] }]) [cert1489]

theorem cert115731139 : Nat.Prime 115731139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 1134619] }]) [cert1134619]

theorem cert3999999999966316979 : Nat.Prime 3999999999966316979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 193, 1467887, 115731139] }]) [cert1467887, cert115731139]

theorem cert10271 : Nat.Prime 10271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 13, 79] }])

theorem cert50891 : Nat.Prime 50891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 727] }])

theorem cert11399 : Nat.Prime 11399 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 41, 139] }])

theorem cert91193 : Nat.Prime 91193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11399] }]) [cert11399]

theorem cert7211963204503 : Nat.Prime 7211963204503 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 37, 50891, 91193] }]) [cert50891, cert91193]

theorem cert3999999999966316903 : Nat.Prime 3999999999966316903 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 10271, 7211963204503] }]) [cert10271, cert7211963204503]

theorem cert1667 : Nat.Prime 1667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17] }])

theorem cert5939 : Nat.Prime 5939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2969] }]) [cert2969]

theorem cert84559483 : Nat.Prime 84559483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 113, 5939] }]) [cert5939]

theorem cert5127179692223 : Nat.Prime 5127179692223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 61, 71, 84559483] }]) [cert84559483]

theorem cert10254359384447 : Nat.Prime 10254359384447 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 5127179692223] }]) [cert5127179692223]

theorem cert3999999999966316867 : Nat.Prime 3999999999966316867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 1667, 10254359384447] }]) [cert1667, cert10254359384447]

theorem cert14813 : Nat.Prime 14813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 23] }])

theorem cert1439 : Nat.Prime 1439 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 719] }])

theorem cert189949 : Nat.Prime 189949 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 11, 1439] }]) [cert1439]

theorem cert984695617 : Nat.Prime 984695617 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 189949] }]) [cert189949]

theorem cert3999999999966316831 : Nat.Prime 3999999999966316831 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 277, 14813, 984695617] }]) [cert14813, cert984695617]

theorem cert5741 : Nat.Prime 5741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 41] }])

theorem cert1361 : Nat.Prime 1361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])

theorem cert5480627 : Nat.Prime 5480627 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 233, 619] }])

theorem cert10665300143 : Nat.Prime 10665300143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 139, 5480627] }]) [cert5480627]

theorem cert87092840967739 : Nat.Prime 87092840967739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1361, 10665300143] }]) [cert1361, cert10665300143]

theorem cert3999999999966316793 : Nat.Prime 3999999999966316793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5741, 87092840967739] }]) [cert5741, cert87092840967739]

theorem cert2437 : Nat.Prime 2437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 29] }])

theorem cert55837 : Nat.Prime 55837 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 47] }])

theorem cert5021 : Nat.Prime 5021 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 251] }])

theorem cert90379 : Nat.Prime 90379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5021] }]) [cert5021]

theorem cert1988339 : Nat.Prime 1988339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 90379] }]) [cert90379]

theorem cert612408413 : Nat.Prime 612408413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 1988339] }]) [cert1988339]

theorem cert3999999999966316657 : Nat.Prime 3999999999966316657 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 2437, 55837, 612408413] }]) [cert2437, cert55837, cert612408413]

theorem cert3121 : Nat.Prime 3121 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])

theorem cert23063 : Nat.Prime 23063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 887] }])

theorem cert6053 : Nat.Prime 6053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 89] }])

theorem cert12107 : Nat.Prime 12107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6053] }]) [cert6053]

theorem cert363211 : Nat.Prime 363211 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 12107] }]) [cert12107]

end Rolled13Anchors
