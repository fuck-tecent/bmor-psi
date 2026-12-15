import Conjectures.Erdos.Oai14Repunit.FiniteRows

namespace RepunitProof.Check

theorem from72 : Span 72 := addSpan row72 (by decide +kernel) endSpan
theorem from71 : Span 71 := addSpan row71 (by decide +kernel) from72
theorem from70 : Span 70 := addSpan row70 (by decide +kernel) from71
theorem from69 : Span 69 := addSpan row69 (by decide +kernel) from70
theorem from68 : Span 68 := addSpan row68 (by decide +kernel) from69
theorem from67 : Span 67 := addSpan row67 (by decide +kernel) from68
theorem from66 : Span 66 := addSpan row66 (by decide +kernel) from67
theorem from65 : Span 65 := addSpan row65 (by decide +kernel) from66
theorem from64 : Span 64 := addSpan row64 (by decide +kernel) from65
theorem from63 : Span 63 := addSpan row63 (by decide +kernel) from64
theorem from62 : Span 62 := addSpan row62 (by decide +kernel) from63
theorem from61 : Span 61 := addSpan row61 (by decide +kernel) from62
theorem from60 : Span 60 := addSpan row60 (by decide +kernel) from61
theorem from59 : Span 59 := addSpan row59 (by decide +kernel) from60
theorem from58 : Span 58 := addSpan row58 (by decide +kernel) from59
theorem from57 : Span 57 := addSpan row57 (by decide +kernel) from58
theorem from56 : Span 56 := addSpan row56 (by decide +kernel) from57
theorem from55 : Span 55 := addSpan row55 (by decide +kernel) from56
theorem from54 : Span 54 := addSpan row54 (by decide +kernel) from55
theorem from53 : Span 53 := addSpan row53 (by decide +kernel) from54
theorem from52 : Span 52 := addSpan row52 (by decide +kernel) from53
theorem from51 : Span 51 := addSpan row51 (by decide +kernel) from52
theorem from50 : Span 50 := addSpan row50 (by decide +kernel) from51
theorem from49 : Span 49 := addSpan row49 (by decide +kernel) from50
theorem from48 : Span 48 := addSpan row48 (by decide +kernel) from49
theorem from47 : Span 47 := addSpan row47 (by decide +kernel) from48
theorem from46 : Span 46 := addSpan row46 (by decide +kernel) from47
theorem from45 : Span 45 := addSpan row45 (by decide +kernel) from46
theorem from44 : Span 44 := addSpan row44 (by decide +kernel) from45
theorem from43 : Span 43 := addSpan row43 (by decide +kernel) from44
theorem from42 : Span 42 := addSpan row42 (by decide +kernel) from43
theorem from41 : Span 41 := addSpan row41 (by decide +kernel) from42
theorem from40 : Span 40 := addSpan row40 (by decide +kernel) from41
theorem from39 : Span 39 := addSpan row39 (by decide +kernel) from40
theorem from38 : Span 38 := addSpan row38 (by decide +kernel) from39
theorem from37 : Span 37 := addSpan row37 (by decide +kernel) from38
theorem from36 : Span 36 := addSpan row36 (by decide +kernel) from37
theorem from35 : Span 35 := addSpan row35 (by decide +kernel) from36
theorem from34 : Span 34 := addSpan row34 (by decide +kernel) from35
theorem from33 : Span 33 := addSpan row33 (by decide +kernel) from34
theorem from32 : Span 32 := addSpan row32 (by decide +kernel) from33
theorem from31 : Span 31 := addSpan row31 (by decide +kernel) from32
theorem from30 : Span 30 := addSpan row30 (by decide +kernel) from31
theorem from29 : Span 29 := addSpan row29 (by decide +kernel) from30
theorem from28 : Span 28 := addSpan row28 (by decide +kernel) from29
theorem from27 : Span 27 := addSpan row27 (by decide +kernel) from28
theorem from26 : Span 26 := addSpan row26 (by decide +kernel) from27
theorem from25 : Span 25 := addSpan row25 (by decide +kernel) from26
theorem from24 : Span 24 := addSpan row24 (by decide +kernel) from25
theorem from23 : Span 23 := addSpan row23 (by decide +kernel) from24
theorem from22 : Span 22 := addSpan row22 (by decide +kernel) from23
theorem from21 : Span 21 := addSpan row21 (by decide +kernel) from22
theorem from20 : Span 20 := addSpan row20 (by decide +kernel) from21
theorem from19 : Span 19 := addSpan row19 (by decide +kernel) from20
theorem from18 : Span 18 := addSpan row18 (by decide +kernel) from19
theorem from17 : Span 17 := addSpan row17 (by decide +kernel) from18
theorem from16 : Span 16 := addSpan row16 (by decide +kernel) from17
theorem from15 : Span 15 := addSpan row15 (by decide +kernel) from16
theorem from14 : Span 14 := addSpan row14 (by decide +kernel) from15
theorem from13 : Span 13 := addSpan row13 (by decide +kernel) from14
theorem from12 : Span 12 := addSpan row12 (by decide +kernel) from13

end RepunitProof.Check

namespace RepunitProof

theorem finite_not_full (x n : ℕ) (hx : 2 ≤ x) (hn : 12 ≤ n)
    (hb : x^(n-6) < 2^67) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ (∑ i ∈ Finset.range n, x^i) →
      p^3 ∣ (∑ i ∈ Finset.range n, x^i)) :=
  Check.from12 x n hx hn hb

end RepunitProof
