import Conjectures.Goldbach.Anon16Fermat5p41.Part7Norm
import Conjectures.Goldbach.Anon16Fermat5p41.Part7CUnits

namespace Fermat541.C41
open NumberField Fermat541.CPack IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
private theorem tail_not_dvd {R : Type*} [CommRing R] {b : R} (hp : Prime b) (x : R) : ¬ b ∣ 1+b*x := by
  intro h
  apply hp.not_isUnit
  exact isUnit_of_dvd_one (by simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_right b x))

omit [NumberField K] in
theorem five_odd {b : 𝓞 K} (hp : Prime b) (hb : b^41=2) : ¬ b ∣ 5 := by
  have h2 : b ∣ 2 := hb ▸ dvd_pow_self b (by decide : 41 ≠ 0)
  intro h
  apply hp.not_isUnit
  apply isUnit_of_dvd_one
  rw [show (1:𝓞 K)=5-2*2 by ring]
  exact dvd_sub h (dvd_mul_of_dvd_left h2 _)

def primeRow6 (b : 𝓞 K) := -3*b^40 - 2*b^39 + 60*b^38 - 42*b^36 + 8*b^35 - 14*b^34 + 19*b^33 + 18*b^32 - 58*b^31 + 11*b^30 + 39*b^29 + 9*b^28 + 29*b^27 - 60*b^26 - 50*b^25 + 48*b^24 + 7*b^23 + 22*b^22 + 5*b^21 - 54*b^20 + 40*b^19 + 24*b^18 - 39*b^17 + 2*b^16 - 47*b^15 + 10*b^14 + 89*b^13 - 13*b^12 - 10*b^11 - 23*b^10 - 62*b^9 + 57*b^8 + 20*b^7 - 37*b^6 + 30*b^5 - 29*b^4 + 28*b^3 + 69*b^2 - 82*b - 41

private def z6E : List ℤ := [-41, -82, 69, 28, -29, 30, -37, 20, 57, -62, -23, -10, -13, 89, 10, -47, 2, -39, 24, 40, -54, 5, 22, 7, 48, -50, -60, 29, 9, 39, 11, -58, 18, 19, -14, 8, -42, 0, 60, -2]
private def z6F : List ℤ := [-38318634033203125, -43204025268554687500, -12213710752868652343750, -5288520224714050292968750, -494210726957948242187500000, -9599040656338080566406250000, 320693439056247669824218750000, 7217202002386358568719482421875, 142250831871157475004231103515625, 1612203253443295224186043261718750, 9639881866069786053572719488281250, 24827659885124565443176759764062500, 42327256109232784624112104409375000, 53720968013198933387639206135937500, 53826946098204480275499970899468750, 42804989796673024181697540007562500, 27168337787574139665728275641316750, 13425182190458921410324331400883450, 5065124114847167465530851744419550, 1348311411883146806264980638857096, 221747268088344803760271169826276, 5652176086130201024999262435716, -4318482712662902375997580567542, -969200522097580120464645991136, 190314864853261807460025464642, 19385269374637768317796902030, -3219056516236150028927290446, -613449837302754215352380660, 38710817944129324081592528, 18735253207144820228005776, 2638517052667807945782238, 187348860357964488584861, 6322289383243344043767, 29337442389218888970, 276376241541657548, 1134317479401482, 2239851352964, 1778385660, 1103474, 1681]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem norm6 (hd : Module.finrank ℚ K = 41) (b : 𝓞 K) (hb : b^41=2) :
    Algebra.norm ℤ (primeRow6 b) = (9765625:ℤ)^2 := by
  have he : primeRow6 b = val b (-3) z6E := by
    simp only [primeRow6,z6E,val]
    push_cast
    ring
  rw [he,norm_value hd b hb z6E z6F (-3) (-95367431640625) (by decide) (by decide) (by decide)
    (cert hb (-3) z6E ((-95367431640625)::z6F) (by decide +kernel) (by decide +kernel))]
  norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis6 (hd : Module.finrank ℚ K = 41) (b : 𝓞 K) (hp : Prime b) (hb : b^41=2) :
    BasisRow b 6 := by
  have hz : primeRow6 b ∣ 5 := by
    refine ⟨-43*b^40 + 47*b^39 + 113*b^38 + 13*b^37 - 114*b^36 - 78*b^35 + 51*b^34 + 66*b^33 + 5*b^32 + 11*b^31 + 50*b^30 - 29*b^29 - 121*b^28 - 46*b^27 + 125*b^26 + 119*b^25 - 34*b^24 - 95*b^23 - 4*b^22 + 18*b^21 - 40*b^20 - 7*b^19 + 124*b^18 + 94*b^17 - 89*b^16 - 153*b^15 + 7*b^14 + 105*b^13 + 26*b^12 - 32*b^11 + 56*b^10 + 58*b^9 - 100*b^8 - 156*b^7 + 44*b^6 + 196*b^5 + 74*b^4 - 98*b^3 - 59*b^2 + 24*b - 49,?_⟩
    unfold primeRow6
    linear_combination (-129*b^39 + 55*b^38 + 3013*b^37 - 2555*b^36 - 8902*b^35 + 1076*b^34 + 10605*b^33 + 6097*b^32 - 6342*b^31 - 11586*b^30 + 1960*b^29 + 10271*b^28 - 1426*b^27 - 7197*b^26 - 1284*b^25 + 6158*b^24 + 6339*b^23 - 3953*b^22 - 5772*b^21 - 182*b^20 - 2544*b^19 + 786*b^18 + 6783*b^17 + 3246*b^16 - 3084*b^15 - 7628*b^14 - 176*b^13 + 9803*b^12 - 1998*b^11 - 11069*b^10 - 161*b^9 + 10100*b^8 + 8794*b^7 - 5635*b^6 - 12342*b^5 + 1512*b^4 + 4570*b^3 - 1465*b^2 + 1517*b + 1002) * hb
  refine ⟨_,of_divisor hz (by rw [norm6 hd b hb];exact IsSquare.sq _),
    fun h => five_odd hp hb (h.trans hz),b^6 + b^5 + b^4 + b^3 + b^2 + b + 1,1+b*(44*b^40 - 7*b^39 - 6*b^38 - 13*b^37 - 33*b^36 + 26*b^35 + 7*b^34 - 22*b^33 + 12*b^32 - 17*b^31 + 12*b^30 + 33*b^29 - 42*b^28 - 21*b^27 - 3*b^26 - 2*b^25 + 60*b^24 - 42*b^22 + 8*b^21 - 14*b^20 + 19*b^19 + 18*b^18 - 58*b^17 + 11*b^16 + 39*b^15 + 9*b^14 + 29*b^13 - 60*b^12 - 50*b^11 + 48*b^10 + 7*b^9 + 22*b^8 + 5*b^7 - 54*b^6 + 40*b^5 + 24*b^4 - 39*b^3 + 2*b^2 - 47*b + 10),?_,tail_not_dvd hp _⟩
  unfold primeRow6
  linear_combination (-44*b^13 + 7*b^12 + 6*b^11 + 13*b^10 + 33*b^9 - 26*b^8 - 7*b^7 + 22*b^6 - 12*b^5 + 17*b^4 - 12*b^3 - 33*b^2 + 42*b + 21) * hb

def primeRow31 (b : 𝓞 K) := b^40 + 2*b^39 - b^38 - 2*b^37 + b^36 + 2*b^35 - b^34 - 2*b^33 + b^32 + 2*b^31 - b^30 - 2*b^29 + b^28 + 2*b^27 - b^26 - 2*b^25 + b^24 + 2*b^23 - b^22 - 2*b^21 + b^20 + 2*b^19 - b^18 - 2*b^17 + b^16 + 2*b^15 - b^14 - 2*b^13 + b^12 + 2*b^11 - b^10 - 2*b^9 + b^8 + 2*b^7 - b^6 - 2*b^5 + b^4 + 2*b^3 - b^2 - 2*b + 1

private def z31E : List ℤ := [1, -2, -1, 2, 1, -2, -1, 2, 1, -2, -1, 2, 1, -2, -1, 2, 1, -2, -1, 2, 1, -2, -1, 2, 1, -2, -1, 2, 1, -2, -1, 2, 1, -2, -1, 2, 1, -2, -1, 2]
private def z31F : List ℤ := [74578565545380115509033203125, -298314262181520462036132812500, 775617081671953201293945312500, -1473672455176711082458496093750, 2181035233661532402038574218750, -2617242280393838882446289062500, 2617242280393838882446289062500, -2224655938334763050079345703125, 1631414354778826236724853515625, -1044105187058448791503906250000, 588495650887489318847656250000, -294247825443744659423828125000, 131279799044132232666015625000, -52511919617652893066406250000, 18904291062355041503906250000, -6143894595265388488769531250, 1807027822136878967285156250, -481874085903167724609375000, 116664252376556396484375000, -25666135522842407226562500, 5133227104568481445312500, -933314019012451171875000, 154199707489013671875000, -23129956123352050781250, 3145674032775878906250, -387159880957031250000, 43017764550781250000, -4301776455078125000, 385676509765625000, -30854120781250000, 2189647281250000, -136852955078125, 7464706640625, -351280312500, 14051212500, -468373750, 12658750, -266500, 4100, -41]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private theorem norm31 (hd : Module.finrank ℚ K = 41) (b : 𝓞 K) (hb : b^41=2) :
    Algebra.norm ℤ (primeRow31 b) = (95367431640625:ℤ)^2 := by
  have he : primeRow31 b = val b (1) z31E := by
    simp only [primeRow31,z31E,val]
    push_cast
    ring
  rw [he,norm_value hd b hb z31E z31F (1) (-9094947017729282379150390625) (by decide) (by decide) (by decide)
    (cert hb (1) z31E ((-9094947017729282379150390625)::z31F) (by decide +kernel) (by decide +kernel))]
  norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 26000000 in
theorem basis31 (hd : Module.finrank ℚ K = 41) (b : 𝓞 K) (hp : Prime b) (hb : b^41=2) :
    BasisRow b 31 := by
  have hz : primeRow31 b ∣ 5 := by
    refine ⟨b^2 + 1,?_⟩
    unfold primeRow31
    linear_combination (-b - 2) * hb
  refine ⟨_,of_divisor hz (by rw [norm31 hd b hb];exact IsSquare.sq _),
    fun h => five_odd hp hb (h.trans hz),b^31 + b^30 + b^28 + b^26 + b^24 + b^22 + b^20 + b^19 + b^18 + b^17 + b^16 + b^15 + b^14 + b^13 + b^12 + b^11 + b^10 + b^9 + b^8 + b^7 + b^6 + b^5 + b^4 + b^3 + b^2 + b + 1,1+b*(-6*b^40 - 6*b^39 - 6*b^38 - 5*b^37 - 6*b^36 - 6*b^35 - 5*b^34 - 5*b^33 - 5*b^32 - 6*b^31 - 4*b^30 - 5*b^29 - 4*b^28 - 7*b^27 - 4*b^26 - 6*b^25 - 5*b^24 - 7*b^23 - 5*b^22 - 6*b^21 - 6*b^20 - 7*b^19 - 6*b^18 - 6*b^17 - 6*b^16 - 8*b^15 - 9*b^14 - 8*b^13 - 8*b^12 - 10*b^11 - 11*b^10 - 10*b^9 - 10*b^8 - 11*b^7 - 11*b^6 - 10*b^5 - 9*b^4 - 11*b^3 - 11*b^2 - 10*b - 9),?_,tail_not_dvd hp _⟩
  unfold primeRow31
  linear_combination (6*b^63 + 6*b^62 + 6*b^61 + 5*b^60 + 6*b^59 + 6*b^58 + 5*b^57 + 5*b^56 + 5*b^55 + 6*b^54 + 4*b^53 + 5*b^52 + 4*b^51 + 7*b^50 + 4*b^49 + 6*b^48 + 5*b^47 + 7*b^46 + 5*b^45 + 6*b^44 + 6*b^43 + 7*b^42 + 6*b^41 + 6*b^40 + 6*b^39 + 8*b^38 + 9*b^37 + 8*b^36 + 8*b^35 + 10*b^34 + 11*b^33 + 10*b^32 + 10*b^31 + 11*b^30 + 11*b^29 + 10*b^28 + 9*b^27 + 11*b^26 + 11*b^25 + 10*b^24 + 9*b^23 + 11*b^22 + 11*b^21 + 10*b^20 + 9*b^19 + 10*b^18 + 10*b^17 + 8*b^16 + 7*b^15 + 8*b^14 + 8*b^13 + 6*b^12 + 5*b^11 + 6*b^10 + 6*b^9 + 4*b^8 + 3*b^7 + 4*b^6 + 4*b^5 + 2*b^4 + b^3 + 2*b^2 + 2*b) * hb

set_option maxHeartbeats 2000000 in
theorem pivots (hd : Module.finrank ℚ K = 41) (b : 𝓞 K) (hb : b^41=2) :
    ∀ n, Pivot n → BasisRow b n := by
  have hp := Fermat541.UnitCert.prime_root hd hb
  intro n hn
  unfold Pivot at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact basis0 b hp hb
  · exact basis1 b hp hb
  · exact basis2 b hp hb
  · exact basis3 b hp hb
  · exact basis4 b hp hb
  · exact basis5 b hp hb
  · exact basis6 hd b hp hb
  · exact basis7 b hp hb
  · exact basis8 b hp hb
  · exact basis9 b hp hb
  · exact basis10 b hp hb
  · exact basis11 b hp hb
  · exact basis12 b hp hb
  · exact basis13 b hp hb
  · exact basis14 b hp hb
  · exact basis16 b hp hb
  · exact basis17 b hp hb
  · exact basis18 b hp hb
  · exact basis20 b hp hb
  · exact basis21 b hp hb
  · exact basis25 b hp hb
  · exact basis31 hd b hp hb
  · exact basis34 b hp hb

end Fermat541.C41
