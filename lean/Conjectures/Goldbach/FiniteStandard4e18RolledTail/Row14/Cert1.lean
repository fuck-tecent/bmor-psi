import Conjectures.Goldbach.FiniteStandard4e18RolledTail.Row14.Cert0
namespace Rolled14Anchors
theorem cert68567 : Nat.Prime 68567 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 34283] }]) [cert34283]

theorem cert1627 : Nat.Prime 1627 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 271] }])

theorem cert1571683 : Nat.Prime 1571683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 23, 1627] }]) [cert1627]

theorem cert3514283189 : Nat.Prime 3514283189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 43, 1571683] }]) [cert1571683]

theorem cert3999999999974705801 : Nat.Prime 3999999999974705801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 83, 68567, 3514283189] }]) [cert68567, cert3514283189]

theorem cert2917 : Nat.Prime 2917 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3] }])

theorem cert5039 : Nat.Prime 5039 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 229] }])

theorem cert221717 : Nat.Prime 221717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 5039] }]) [cert5039]

theorem cert10642417 : Nat.Prime 10642417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 221717] }]) [cert221717]

theorem cert35503103113 : Nat.Prime 35503103113 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 139, 10642417] }]) [cert10642417]

theorem cert14084507042164457 : Nat.Prime 14084507042164457 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 2917, 35503103113] }]) [cert2917, cert35503103113]

theorem cert3999999999974705789 : Nat.Prime 3999999999974705789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 71, 14084507042164457] }]) [cert14084507042164457]

theorem cert631583 : Nat.Prime 631583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 197, 229] }])

theorem cert5459603032229 : Nat.Prime 5459603032229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 107, 1063, 631583] }]) [cert1063, cert631583]

theorem cert3999999999974705767 : Nat.Prime 3999999999974705767 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13, 31, 101, 5459603032229] }]) [cert5459603032229]

theorem cert2239 : Nat.Prime 2239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 373] }])

theorem cert549569 : Nat.Prime 549569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 31, 277] }])

theorem cert6426301567013 : Nat.Prime 6426301567013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 359, 479, 549569] }]) [cert549569]

theorem cert3999999999974705747 : Nat.Prime 3999999999974705747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 139, 2239, 6426301567013] }]) [cert2239, cert6426301567013]

theorem cert53087 : Nat.Prime 53087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 19, 127] }])

theorem cert21726647531 : Nat.Prime 21726647531 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 17, 37, 157, 449] }])

theorem cert12558002272919 : Nat.Prime 12558002272919 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 17, 21726647531] }]) [cert21726647531]

theorem cert3999999999974705719 : Nat.Prime 3999999999974705719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 53087, 12558002272919] }]) [cert53087, cert12558002272919]

theorem cert4583 : Nat.Prime 4583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 29, 79] }])

theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])

theorem cert433429 : Nat.Prime 433429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 1901] }]) [cert1901]

theorem cert241896468310033 : Nat.Prime 241896468310033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43, 59, 4583, 433429] }]) [cert4583, cert433429]

theorem cert3999999999974705689 : Nat.Prime 3999999999974705689 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 13, 53, 241896468310033] }]) [cert241896468310033]

theorem cert236329 : Nat.Prime 236329 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 43, 229] }])

theorem cert578137627 : Nat.Prime 578137627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 61, 151, 317] }])

theorem cert650982968003 : Nat.Prime 650982968003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 563, 578137627] }]) [cert578137627]

theorem cert3999999999974705663 : Nat.Prime 3999999999974705663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 236329, 650982968003] }]) [cert236329, cert650982968003]

theorem cert1087 : Nat.Prime 1087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181] }])

theorem cert4349 : Nat.Prime 4349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1087] }]) [cert1087]

theorem cert2395209580823177 : Nat.Prime 2395209580823177 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 23, 41, 137, 179, 229, 4349] }]) [cert4349]

theorem cert3999999999974705591 : Nat.Prime 3999999999974705591 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 167, 2395209580823177] }]) [cert2395209580823177]

theorem cert60913 : Nat.Prime 60913 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 47] }])

theorem cert365479 : Nat.Prime 365479 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 60913] }]) [cert60913]

theorem cert569479 : Nat.Prime 569479 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13, 149] }])

theorem cert19531 : Nat.Prime 19531 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 7, 31] }])

theorem cert1601543 : Nat.Prime 1601543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 19531] }]) [cert19531]

theorem cert3999999999974705557 : Nat.Prime 3999999999974705557 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 365479, 569479, 1601543] }]) [cert365479, cert569479, cert1601543]

theorem cert269473 : Nat.Prime 269473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 401] }])

theorem cert4790152049 : Nat.Prime 4790152049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 101, 269473] }]) [cert269473]

theorem cert3999999999974705539 : Nat.Prime 3999999999974705539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 37, 73, 433, 4790152049] }]) [cert4790152049]

theorem cert5059 : Nat.Prime 5059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 281] }])

theorem cert2551 : Nat.Prime 2551 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17] }])

theorem cert22066151 : Nat.Prime 22066151 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 173, 2551] }]) [cert2551]

theorem cert132396907 : Nat.Prime 132396907 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 22066151] }]) [cert22066151]

theorem cert794381443 : Nat.Prime 794381443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 132396907] }]) [cert132396907]

theorem cert1830254844673 : Nat.Prime 1830254844673 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 794381443] }]) [cert794381443]

theorem cert222222222220816969 : Nat.Prime 222222222220816969 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5059, 1830254844673] }]) [cert5059, cert1830254844673]

theorem cert3999999999974705443 : Nat.Prime 3999999999974705443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 222222222220816969] }]) [cert222222222220816969]

theorem cert1381 : Nat.Prime 1381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23] }])

theorem cert2161 : Nat.Prime 2161 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5] }])

theorem cert171761 : Nat.Prime 171761 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 19, 113] }])

theorem cert41885293939 : Nat.Prime 41885293939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97, 419, 171761] }]) [cert171761]

theorem cert362056480808717 : Nat.Prime 362056480808717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2161, 41885293939] }]) [cert2161, cert41885293939]

theorem cert3999999999974705417 : Nat.Prime 3999999999974705417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1381, 362056480808717] }]) [cert1381, cert362056480808717]

theorem cert1871 : Nat.Prime 1871 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 11, 17] }])

theorem cert33679 : Nat.Prime 33679 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1871] }]) [cert1871]

theorem cert4523 : Nat.Prime 4523 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 17, 19] }])

theorem cert236779051 : Nat.Prime 236779051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 349, 4523] }]) [cert4523]

theorem cert625096694641 : Nat.Prime 625096694641 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 11, 236779051] }]) [cert236779051]

theorem cert3999999999974705411 : Nat.Prime 3999999999974705411 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 19, 33679, 625096694641] }]) [cert33679, cert625096694641]

theorem cert33713 : Nat.Prime 33713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 43] }])

theorem cert8967659 : Nat.Prime 8967659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 19, 33713] }]) [cert33713]

theorem cert127079 : Nat.Prime 127079 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 29, 313] }])

theorem cert743412151 : Nat.Prime 743412151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13, 127079] }]) [cert127079]

theorem cert3999999999974705401 : Nat.Prime 3999999999974705401 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 8967659, 743412151] }]) [cert8967659, cert743412151]

theorem cert17041 : Nat.Prime 17041 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 71] }])

theorem cert5417 : Nat.Prime 5417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 677] }])

theorem cert1149725749 : Nat.Prime 1149725749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 769, 5417] }]) [cert5417]

theorem cert101175865913 : Nat.Prime 101175865913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 1149725749] }]) [cert1149725749]

theorem cert11736400445909 : Nat.Prime 11736400445909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 101175865913] }]) [cert101175865913]

theorem cert3999999999974705381 : Nat.Prime 3999999999974705381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17041, 11736400445909] }]) [cert17041, cert11736400445909]

theorem cert47527 : Nat.Prime 47527 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 89] }])

theorem cert1286419 : Nat.Prime 1286419 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 109, 281] }])

theorem cert12864191 : Nat.Prime 12864191 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 1286419] }]) [cert1286419]

theorem cert25728383 : Nat.Prime 25728383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 12864191] }]) [cert12864191]

theorem cert29844924281 : Nat.Prime 29844924281 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 29, 25728383] }]) [cert25728383]

theorem cert3999999999974705341 : Nat.Prime 3999999999974705341 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 47, 47527, 29844924281] }]) [cert47527, cert29844924281]

theorem cert1367 : Nat.Prime 1367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 683] }])

theorem cert191707 : Nat.Prime 191707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 89, 359] }])

theorem cert3163 : Nat.Prime 3163 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 31] }])

theorem cert3808253 : Nat.Prime 3808253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 43, 3163] }]) [cert3163]

theorem cert3999999999974705257 : Nat.Prime 3999999999974705257 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 167, 1367, 191707, 3808253] }]) [cert1367, cert191707, cert3808253]

theorem cert2267 : Nat.Prime 2267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 103] }])

theorem cert83625097 : Nat.Prime 83625097 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29, 53, 2267] }]) [cert2267]

theorem cert1282511 : Nat.Prime 1282511 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 277, 463] }])

theorem cert284717443 : Nat.Prime 284717443 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37, 1282511] }]) [cert1282511]

theorem cert1138869773 : Nat.Prime 1138869773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 284717443] }]) [cert284717443]

theorem cert3999999999974705203 : Nat.Prime 3999999999974705203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 83625097, 1138869773] }]) [cert83625097, cert1138869773]

theorem cert1490297 : Nat.Prime 1490297 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 107, 1741] }]) [cert1741]

theorem cert8941783 : Nat.Prime 8941783 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1490297] }]) [cert1490297]

theorem cert645786244748903 : Nat.Prime 645786244748903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 29, 61, 137, 149, 8941783] }]) [cert8941783]

theorem cert3999999999974705183 : Nat.Prime 3999999999974705183 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 163, 645786244748903] }]) [cert645786244748903]

theorem cert6011 : Nat.Prime 6011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 601] }])

theorem cert2531 : Nat.Prime 2531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 23] }])

theorem cert62119 : Nat.Prime 62119 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 17, 29] }])

theorem cert248477 : Nat.Prime 248477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 62119] }]) [cert62119]

theorem cert33272334054023 : Nat.Prime 33272334054023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 2531, 3779, 248477] }]) [cert2531, cert3779, cert248477]

theorem cert66544668108047 : Nat.Prime 66544668108047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 33272334054023] }]) [cert33272334054023]

theorem cert3999999999974705171 : Nat.Prime 3999999999974705171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 6011, 66544668108047] }]) [cert6011, cert66544668108047]

theorem cert34039 : Nat.Prime 34039 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31, 61] }])

theorem cert9689 : Nat.Prime 9689 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 173] }])

theorem cert716987 : Nat.Prime 716987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 9689] }]) [cert9689]

theorem cert326946073 : Nat.Prime 326946073 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 19, 716987] }]) [cert716987]

theorem cert4273504273477249 : Nat.Prime 4273504273477249 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 34039, 326946073] }]) [cert34039, cert326946073]

theorem cert51282051281726989 : Nat.Prime 51282051281726989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4273504273477249] }]) [cert4273504273477249]

theorem cert3999999999974705143 : Nat.Prime 3999999999974705143 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 51282051281726989] }]) [cert51282051281726989]

theorem cert19319 : Nat.Prime 19319 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 13, 743] }])

theorem cert61609 : Nat.Prime 61609 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 17, 151] }])

theorem cert11540414531617 : Nat.Prime 11540414531617 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 101, 19319, 61609] }]) [cert19319, cert61609]

theorem cert3999999999974705137 : Nat.Prime 3999999999974705137 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29, 83, 11540414531617] }]) [cert11540414531617]

theorem cert21713 : Nat.Prime 21713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 59] }])

theorem cert402697 : Nat.Prime 402697 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 17, 47] }])

theorem cert181818181817032051 : Nat.Prime 181818181817032051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 73, 211, 21713, 402697] }]) [cert21713, cert402697]

theorem cert3999999999974705123 : Nat.Prime 3999999999974705123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 181818181817032051] }]) [cert181818181817032051]

theorem cert3999999999974705101 : Nat.Prime 3999999999974705101 := by
  primality (cert := .witnesses [.lucas { root := 30, primeFactors := [2, 3, 5, 11, 73, 211, 21713, 402697] }]) [cert21713, cert402697]

theorem cert979337 : Nat.Prime 979337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 19, 379] }])

theorem cert1251498669649 : Nat.Prime 1251498669649 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 79, 337, 979337] }]) [cert979337]

theorem cert3999999999974705033 : Nat.Prime 3999999999974705033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 67, 89, 1251498669649] }]) [cert1251498669649]

theorem cert307093 : Nat.Prime 307093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 157, 163] }])

theorem cert759691 : Nat.Prime 759691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23, 367] }])

theorem cert1071601 : Nat.Prime 1071601 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 19, 47] }])

theorem cert3999999999974705009 : Nat.Prime 3999999999974705009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 307093, 759691, 1071601] }]) [cert307093, cert759691, cert1071601]

theorem cert2029 : Nat.Prime 2029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13] }])

theorem cert73651 : Nat.Prime 73651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 491] }])

theorem cert441907 : Nat.Prime 441907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 73651] }]) [cert73651]

theorem cert5655525787 : Nat.Prime 5655525787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 79, 441907] }]) [cert441907]

theorem cert3999999999974704987 : Nat.Prime 3999999999974704987 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 41, 109, 2029, 5655525787] }]) [cert2029, cert5655525787]

theorem cert257797 : Nat.Prime 257797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 31] }])

theorem cert732271 : Nat.Prime 732271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 11, 317] }])

theorem cert755109067949 : Nat.Prime 755109067949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 257797, 732271] }]) [cert257797, cert732271]

theorem cert6711409395930713 : Nat.Prime 6711409395930713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 101, 755109067949] }]) [cert755109067949]

theorem cert3999999999974704949 : Nat.Prime 3999999999974704949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 149, 6711409395930713] }]) [cert6711409395930713]

theorem cert1453 : Nat.Prime 1453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11] }])

theorem cert1459 : Nat.Prime 1459 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3] }])

theorem cert93377 : Nat.Prime 93377 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1459] }]) [cert1459]

theorem cert52631 : Nat.Prime 52631 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 19, 277] }])

theorem cert631573 : Nat.Prime 631573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 52631] }]) [cert52631]

theorem cert7578877 : Nat.Prime 7578877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 631573] }]) [cert631573]

theorem cert3999999999974704931 : Nat.Prime 3999999999974704931 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 389, 1453, 93377, 7578877] }]) [cert1453, cert93377, cert7578877]

theorem cert4513 : Nat.Prime 4513 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 47] }])

theorem cert106543 : Nat.Prime 106543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1973] }]) [cert1973]

theorem cert1543 : Nat.Prime 1543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 257] }])

theorem cert92581 : Nat.Prime 92581 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 1543] }]) [cert1543]

theorem cert555487 : Nat.Prime 555487 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 92581] }]) [cert92581]

theorem cert79990129 : Nat.Prime 79990129 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 555487] }]) [cert555487]

theorem cert34089553256189 : Nat.Prime 34089553256189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 106543, 79990129] }]) [cert106543, cert79990129]

theorem cert3999999999974704883 : Nat.Prime 3999999999974704883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 4513, 34089553256189] }]) [cert4513, cert34089553256189]

theorem cert2663 : Nat.Prime 2663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11] }])

theorem cert463363 : Nat.Prime 463363 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 2663] }]) [cert2663]

theorem cert2543 : Nat.Prime 2543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 41] }])

theorem cert5087 : Nat.Prime 5087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2543] }]) [cert2543]

theorem cert74748379 : Nat.Prime 74748379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 79, 5087] }]) [cert5087]

theorem cert59948199959 : Nat.Prime 59948199959 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 401, 74748379] }]) [cert74748379]

theorem cert3999999999974704849 : Nat.Prime 3999999999974704849 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 463363, 59948199959] }]) [cert463363, cert59948199959]

theorem cert7309 : Nat.Prime 7309 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 29] }])

theorem cert39499 : Nat.Prime 39499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 227] }])

theorem cert11547927641 : Nat.Prime 11547927641 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7309, 39499] }]) [cert7309, cert39499]

theorem cert69287565847 : Nat.Prime 69287565847 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11547927641] }]) [cert11547927641]

theorem cert1615508885288653 : Nat.Prime 1615508885288653 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29, 67, 69287565847] }]) [cert69287565847]

theorem cert3999999999974704829 : Nat.Prime 3999999999974704829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 619, 1615508885288653] }]) [cert1615508885288653]

theorem cert19541 : Nat.Prime 19541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 977] }])

theorem cert2129 : Nat.Prime 2129 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 19] }])

theorem cert215961503 : Nat.Prime 215961503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 67, 757, 2129] }]) [cert2129]

theorem cert3999999999974704813 : Nat.Prime 3999999999974704813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 113, 233, 19541, 215961503] }]) [cert19541, cert215961503]

theorem cert20353 : Nat.Prime 20353 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 53] }])

theorem cert23081 : Nat.Prime 23081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 577] }])

theorem cert14541031 : Nat.Prime 14541031 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 7, 23081] }]) [cert23081]

theorem cert542903933417 : Nat.Prime 542903933417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 359, 14541031] }]) [cert14541031]

theorem cert3999999999974704763 : Nat.Prime 3999999999974704763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 181, 20353, 542903933417] }]) [cert20353, cert542903933417]

theorem cert8377 : Nat.Prime 8377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 349] }])

theorem cert3042491 : Nat.Prime 3042491 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 17, 1627] }]) [cert1627]

theorem cert188634443 : Nat.Prime 188634443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 3042491] }]) [cert3042491]

theorem cert3999999999974704741 : Nat.Prime 3999999999974704741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 41, 8377, 188634443] }]) [cert8377, cert188634443]

theorem cert1663 : Nat.Prime 1663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 277] }])

theorem cert3143071 : Nat.Prime 3143071 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 1663] }]) [cert1663]

theorem cert142979 : Nat.Prime 142979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 67, 97] }])

theorem cert33457087 : Nat.Prime 33457087 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 142979] }]) [cert142979]

theorem cert3999999999974704727 : Nat.Prime 3999999999974704727 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 7, 11, 13, 19, 3143071, 33457087] }]) [cert3143071, cert33457087]

theorem cert641721341 : Nat.Prime 641721341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 37, 41, 1627] }]) [cert1627]

theorem cert455062571100649 : Nat.Prime 455062571100649 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 7, 67, 641721341] }]) [cert641721341]

theorem cert3999999999974704711 : Nat.Prime 3999999999974704711 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 293, 455062571100649] }]) [cert455062571100649]

theorem cert13789 : Nat.Prime 13789 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 383] }])

theorem cert3061159 : Nat.Prime 3061159 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 37, 13789] }]) [cert13789]

theorem cert1097 : Nat.Prime 1097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 137] }])

theorem cert368593 : Nat.Prime 368593 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 1097] }]) [cert1097]

theorem cert54445609217 : Nat.Prime 54445609217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 577, 368593] }]) [cert368593]

theorem cert326673655303 : Nat.Prime 326673655303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 54445609217] }]) [cert54445609217]

theorem cert3999999999974704709 : Nat.Prime 3999999999974704709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3061159, 326673655303] }]) [cert3061159, cert326673655303]

theorem cert1193 : Nat.Prime 1193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 149] }])

theorem cert511811 : Nat.Prime 511811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 31, 127] }])

theorem cert3070867 : Nat.Prime 3070867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 511811] }]) [cert511811]

theorem cert223921 : Nat.Prime 223921 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 311] }])

theorem cert23735627 : Nat.Prime 23735627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 223921] }]) [cert223921]

theorem cert3999999999974704703 : Nat.Prime 3999999999974704703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 1193, 3070867, 23735627] }]) [cert1193, cert3070867, cert23735627]

theorem cert26713 : Nat.Prime 26713 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 53] }])

theorem cert106853 : Nat.Prime 106853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 26713] }]) [cert26713]

theorem cert3677 : Nat.Prime 3677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 919] }])

theorem cert85453481 : Nat.Prime 85453481 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 83, 3677] }]) [cert3677]

theorem cert3999999999974704511 : Nat.Prime 3999999999974704511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 71, 617, 106853, 85453481] }]) [cert106853, cert85453481]

theorem cert58477 : Nat.Prime 58477 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 443] }])

theorem cert3391667 : Nat.Prime 3391667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 58477] }]) [cert58477]

theorem cert7027 : Nat.Prime 7027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1171] }]) [cert1171]

theorem cert210811 : Nat.Prime 210811 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 7027] }]) [cert7027]

theorem cert234000211 : Nat.Prime 234000211 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 37, 210811] }]) [cert210811]

theorem cert196560177241 : Nat.Prime 196560177241 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 234000211] }]) [cert234000211]

theorem cert3999999999974704483 : Nat.Prime 3999999999974704483 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3391667, 196560177241] }]) [cert3391667, cert196560177241]

theorem cert4211 : Nat.Prime 4211 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 421] }])

theorem cert12739 : Nat.Prime 12739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 193] }])

theorem cert1375813 : Nat.Prime 1375813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 12739] }]) [cert12739]

theorem cert958921 : Nat.Prime 958921 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 61, 131] }])

theorem cert28767631 : Nat.Prime 28767631 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 958921] }]) [cert958921]

theorem cert158315522836013 : Nat.Prime 158315522836013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1375813, 28767631] }]) [cert1375813, cert28767631]

theorem cert3999999999974704459 : Nat.Prime 3999999999974704459 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 4211, 158315522836013] }]) [cert4211, cert158315522836013]

theorem cert84567121 : Nat.Prime 84567121 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 11, 103, 311] }])

theorem cert7883284411 : Nat.Prime 7883284411 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 59, 269, 5519] }]) [cert5519]

theorem cert3999999999974704387 : Nat.Prime 3999999999974704387 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 84567121, 7883284411] }]) [cert84567121, cert7883284411]

theorem cert8733624454093241 : Nat.Prime 8733624454093241 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 13, 23, 41, 137, 167, 179, 4349] }]) [cert4349]

theorem cert3999999999974704379 : Nat.Prime 3999999999974704379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 229, 8733624454093241] }]) [cert8733624454093241]

theorem cert570529 : Nat.Prime 570529 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 283] }])

theorem cert5327131 : Nat.Prime 5327131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 41, 61, 71] }])

theorem cert436824743 : Nat.Prime 436824743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 5327131] }]) [cert5327131]

theorem cert3999999999974704351 : Nat.Prime 3999999999974704351 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 107, 570529, 436824743] }]) [cert570529, cert436824743]

theorem cert8803 : Nat.Prime 8803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 163] }])

theorem cert1667 : Nat.Prime 1667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17] }])

theorem cert13337 : Nat.Prime 13337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1667] }]) [cert1667]

theorem cert6257 : Nat.Prime 6257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 23] }])

theorem cert187711 : Nat.Prime 187711 := by
  primality (cert := .witnesses [.lucas { root := 21, primeFactors := [2, 3, 5, 6257] }]) [cert6257]

theorem cert3999999999974704343 : Nat.Prime 3999999999974704343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 151, 601, 8803, 13337, 187711] }]) [cert8803, cert13337, cert187711]

theorem cert7829 : Nat.Prime 7829 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 103] }])

theorem cert3079 : Nat.Prime 3079 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 19] }])

theorem cert854268551 : Nat.Prime 854268551 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 31, 179, 3079] }]) [cert3079]

theorem cert3999999999974704321 : Nat.Prime 3999999999974704321 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5, 7, 89, 7829, 854268551] }]) [cert7829, cert854268551]

theorem cert1493 : Nat.Prime 1493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 373] }])

theorem cert4861 : Nat.Prime 4861 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])

theorem cert2965211 : Nat.Prime 2965211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 61, 4861] }]) [cert4861]

theorem cert5930423 : Nat.Prime 5930423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2965211] }]) [cert2965211]

theorem cert1043754449 : Nat.Prime 1043754449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 5930423] }]) [cert5930423]

theorem cert3999999999974704307 : Nat.Prime 3999999999974704307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 47, 83, 1493, 1043754449] }]) [cert1493, cert1043754449]

theorem cert1153 : Nat.Prime 1153 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3] }])

theorem cert249383 : Nat.Prime 249383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 47, 379] }])

theorem cert66666666666245071 : Nat.Prime 66666666666245071 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 887, 1153, 8713, 249383] }]) [cert1153, cert8713, cert249383]

theorem cert3999999999974704261 : Nat.Prime 3999999999974704261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 66666666666245071] }]) [cert66666666666245071]

theorem cert3539 : Nat.Prime 3539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 61] }])

theorem cert1823 : Nat.Prime 1823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 911] }])

theorem cert25523 : Nat.Prime 25523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1823] }]) [cert1823]

theorem cert51047 : Nat.Prime 51047 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 25523] }]) [cert25523]

theorem cert621023508841 : Nat.Prime 621023508841 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 7, 2069, 51047] }]) [cert2069, cert51047]

theorem cert3999999999974704181 : Nat.Prime 3999999999974704181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 13, 3539, 621023508841] }]) [cert3539, cert621023508841]

end Rolled14Anchors
