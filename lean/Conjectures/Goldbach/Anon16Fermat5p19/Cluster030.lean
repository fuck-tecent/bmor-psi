import Conjectures.Goldbach.Anon16Fermat5p19.Cluster021
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Fermat519.RealNine

variable {R : Type*} [CommRing R] {t : R}

theorem g_double (h : g t = 0) : g (t^2 - 2) = 0 := by
  unfold g at *
  linear_combination -((-t)^9+(-t)^8-8*(-t)^7-7*(-t)^6+21*(-t)^5+15*(-t)^4-20*(-t)^3-10*(-t)^2+5*(-t)+1)*h

def orb (f : R → R) : ℕ → R → R
| 0, _ => 1
| n+1, x => f x * orb f n (x^2 - 2)

set_option maxHeartbeats 900000 in
theorem orb_19_1 (h : g t = 0) : orb (fun t => 2 - t) 1 t = 2 - t := by
  rw [orb,orb]
  ring

set_option maxHeartbeats 900000 in
theorem orb_19_2 (h : g t = 0) : orb (fun t => 2 - t) 2 t = t^3 - 2*t^2 - 4*t + 8 := by
  rw [orb,orb_19_1 (g_double h)]
  ring

set_option maxHeartbeats 900000 in
theorem orb_19_3 (h : g t = 0) : orb (fun t => 2 - t) 3 t = -t^7 + 2*t^6 + 8*t^5 - 16*t^4 - 16*t^3 + 32*t^2 := by
  rw [orb,orb_19_2 (g_double h)]
  ring

set_option maxHeartbeats 900000 in
theorem orb_19_4 (h : g t = 0) : orb (fun t => 2 - t) 4 t = -16*t^8 + 128*t^6 - 8*t^5 - 328*t^4 + 40*t^3 + 277*t^2 - 50*t - 15 := by
  rw [orb,orb_19_3 (g_double h)]
  unfold g at h
  linear_combination (t^6 - 3*t^5 - 5*t^4 + 20*t^3 - 2*t^2 - 25*t + 15)*h

set_option maxHeartbeats 900000 in
theorem orb_19_5 (h : g t = 0) : orb (fun t => 2 - t) 5 t = -8*t^8 + 8*t^7 + 64*t^6 - 45*t^5 - 166*t^4 + 46*t^3 + 148*t^2 + 31*t + 2 := by
  rw [orb,orb_19_4 (g_double h)]
  unfold g at h
  linear_combination (16*t^8 - 48*t^7 - 80*t^6 + 320*t^5 + 32*t^4 - 592*t^3 + 184*t^2 + 232*t - 48)*h

set_option maxHeartbeats 900000 in
theorem orb_19_6 (h : g t = 0) : orb (fun t => 2 - t) 6 t = -40*t^8 + 273*t^6 + 14*t^5 - 543*t^4 - 98*t^3 + 306*t^2 + 116*t + 13 := by
  rw [orb,orb_19_5 (g_double h)]
  unfold g at h
  linear_combination (8*t^8 - 24*t^7 - 48*t^6 + 184*t^5 + 40*t^4 - 408*t^3 + 101*t^2 + 257*t - 69)*h

set_option maxHeartbeats 900000 in
theorem orb_19_7 (h : g t = 0) : orb (fun t => 2 - t) 7 t = -56*t^8 - 80*t^7 + 400*t^6 + 560*t^5 - 853*t^4 - 1190*t^3 + 473*t^2 + 742*t + 107 := by
  rw [orb,orb_19_6 (g_double h)]
  unfold g at h
  linear_combination (40*t^8 - 120*t^7 - 200*t^6 + 800*t^5 + 127*t^4 - 1621*t^3 + 379*t^2 + 1058*t - 337)*h

set_option maxHeartbeats 900000 in
theorem orb_19_8 (h : g t = 0) : orb (fun t => 2 - t) 8 t = -15*t^8 - 26*t^7 + 87*t^6 + 146*t^5 - 137*t^4 - 214*t^3 + 62*t^2 + 84*t + 17 := by
  rw [orb,orb_19_7 (g_double h)]
  unfold g at h
  linear_combination (56*t^8 - 168*t^7 - 200*t^6 + 880*t^5 - 80*t^4 - 1096*t^3 + 328*t^2 + 320*t - 75)*h

set_option maxHeartbeats 900000 in
theorem orb_19_9 (h : g t = 0) : orb (fun t => 2 - t) 9 t = 19 := by
  rw [orb,orb_19_8 (g_double h)]
  unfold g at h
  linear_combination (15*t^8 - 45*t^7 - 49*t^6 + 222*t^5 - 15*t^4 - 290*t^3 + 90*t^2 + 84*t - 17)*h

set_option maxHeartbeats 900000 in
theorem orb_37_1 (h : g t = 0) : orb (fun t => 2*t - 1) 1 t = 2*t - 1 := by
  rw [orb,orb]
  ring

set_option maxHeartbeats 900000 in
theorem orb_37_2 (h : g t = 0) : orb (fun t => 2*t - 1) 2 t = 4*t^3 - 2*t^2 - 10*t + 5 := by
  rw [orb,orb_37_1 (g_double h)]
  ring

set_option maxHeartbeats 900000 in
theorem orb_37_3 (h : g t = 0) : orb (fun t => 2*t - 1) 3 t = 8*t^7 - 4*t^6 - 52*t^5 + 26*t^4 + 92*t^3 - 46*t^2 - 30*t + 15 := by
  rw [orb,orb_37_2 (g_double h)]
  ring

set_option maxHeartbeats 900000 in
theorem orb_37_4 (h : g t = 0) : orb (fun t => 2*t - 1) 4 t = -10*t^8 + 80*t^6 - 20*t^5 - 190*t^4 + 100*t^3 + 106*t^2 - 98*t + 21 := by
  rw [orb,orb_37_3 (g_double h)]
  unfold g at h
  linear_combination (16*t^6 - 24*t^5 - 80*t^4 + 116*t^3 + 76*t^2 - 112*t + 24)*h

set_option maxHeartbeats 900000 in
theorem orb_37_5 (h : g t = 0) : orb (fun t => 2*t - 1) 5 t = -50*t^8 + 20*t^7 + 400*t^6 - 168*t^5 - 1006*t^4 + 406*t^3 + 802*t^2 - 248*t - 61 := by
  rw [orb,orb_37_4 (g_double h)]
  unfold g at h
  linear_combination (-20*t^8 + 30*t^7 + 130*t^6 - 190*t^5 - 220*t^4 + 320*t^3 + 10*t^2 - 50*t + 60)*h

set_option maxHeartbeats 900000 in
theorem orb_37_6 (h : g t = 0) : orb (fun t => 2*t - 1) 6 t = -10*t^8 + 174*t^6 - 52*t^5 - 762*t^4 + 286*t^3 + 948*t^2 - 304*t - 71 := by
  rw [orb,orb_37_5 (g_double h)]
  unfold g at h
  linear_combination (-100*t^8 + 150*t^7 + 690*t^6 - 1010*t^5 - 1280*t^4 + 1860*t^3 + 314*t^2 - 646*t + 156)*h

set_option maxHeartbeats 900000 in
theorem orb_37_7 (h : g t = 0) : orb (fun t => 2*t - 1) 7 t = 130*t^8 + 10*t^7 - 830*t^6 - 70*t^5 + 1418*t^4 + 166*t^3 - 508*t^2 + 34*t + 23 := by
  rw [orb,orb_37_6 (g_double h)]
  unfold g at h
  linear_combination (-20*t^8 + 30*t^7 + 130*t^6 - 190*t^5 - 32*t^4 + 38*t^3 - 524*t^2 + 704*t - 112)*h

set_option maxHeartbeats 900000 in
theorem orb_37_8 (h : g t = 0) : orb (fun t => 2*t - 1) 8 t = 186*t^8 - 158*t^7 - 1230*t^6 + 980*t^5 + 2302*t^4 - 1516*t^3 - 1252*t^2 + 516*t + 101 := by
  rw [orb,orb_37_7 (g_double h)]
  unfold g at h
  linear_combination (260*t^8 - 390*t^7 - 1670*t^6 + 2440*t^5 + 3190*t^4 - 4660*t^3 - 1640*t^2 + 2810*t - 504)*h

set_option maxHeartbeats 900000 in
theorem orb_37_9 (h : g t = 0) : orb (fun t => 2*t - 1) 9 t = 37 := by
  rw [orb,orb_37_8 (g_double h)]
  unfold g at h
  linear_combination (372*t^8 - 558*t^7 - 2734*t^6 + 4008*t^5 + 6030*t^4 - 8780*t^3 - 3420*t^2 + 5652*t - 818)*h

set_option maxHeartbeats 900000 in
theorem orb_113_1 (h : g t = 0) : orb (fun t => t^2 - t - 3) 1 t = t^2 - t - 3 := by
  rw [orb,orb]
  ring

set_option maxHeartbeats 900000 in
theorem orb_113_2 (h : g t = 0) : orb (fun t => t^2 - t - 3) 2 t = t^6 - t^5 - 8*t^4 + 5*t^3 + 18*t^2 - 3*t - 9 := by
  rw [orb,orb_113_1 (g_double h)]
  ring

set_option maxHeartbeats 900000 in
theorem orb_113_3 (h : g t = 0) : orb (fun t => t^2 - t - 3) 3 t = -2*t^8 - 3*t^7 + 11*t^6 + 18*t^5 - 12*t^4 - 33*t^3 - 10*t^2 + 20*t + 14 := by
  rw [orb,orb_113_2 (g_double h)]
  unfold g at h
  linear_combination (t^5 - 2*t^4 - 6*t^3 + 10*t^2 + 8*t - 5)*h

set_option maxHeartbeats 900000 in
theorem orb_113_4 (h : g t = 0) : orb (fun t => t^2 - t - 3) 4 t = 6*t^7 + 6*t^6 - 36*t^5 - 37*t^4 + 61*t^3 + 60*t^2 - 34*t - 29 := by
  rw [orb,orb_113_3 (g_double h)]
  unfold g at h
  linear_combination (-2*t^9 + 4*t^8 + 15*t^7 - 26*t^6 - 42*t^5 + 56*t^4 + 54*t^3 - 49*t^2 - 27*t + 11)*h

set_option maxHeartbeats 900000 in
theorem orb_113_5 (h : g t = 0) : orb (fun t => t^2 - t - 3) 5 t = 8*t^8 + 6*t^7 - 76*t^6 - 45*t^5 + 236*t^4 + 110*t^3 - 254*t^2 - 72*t + 67 := by
  rw [orb,orb_113_4 (g_double h)]
  unfold g at h
  linear_combination (6*t^7 - 12*t^6 - 36*t^5 + 60*t^4 + 72*t^3 - 78*t^2 - 55*t + 32)*h

set_option maxHeartbeats 900000 in
theorem orb_113_6 (h : g t = 0) : orb (fun t => t^2 - t - 3) 6 t = 25*t^8 + 6*t^7 - 197*t^6 - 55*t^5 + 505*t^4 + 137*t^3 - 472*t^2 - 90*t + 131 := by
  rw [orb,orb_113_5 (g_double h)]
  unfold g at h
  linear_combination (8*t^9 - 16*t^8 - 66*t^7 + 116*t^6 + 178*t^5 - 232*t^4 - 167*t^3 + 84*t^2 + 3*t + 28)*h

set_option maxHeartbeats 900000 in
theorem orb_113_7 (h : g t = 0) : orb (fun t => t^2 - t - 3) 7 t = -67*t^8 - 50*t^7 + 526*t^6 + 362*t^5 - 1364*t^4 - 782*t^3 + 1303*t^2 + 464*t - 346 := by
  rw [orb,orb_113_6 (g_double h)]
  unfold g at h
  linear_combination (25*t^9 - 50*t^8 - 219*t^7 + 388*t^6 + 686*t^5 - 959*t^4 - 932*t^3 + 836*t^2 + 480*t - 227)*h

set_option maxHeartbeats 900000 in
theorem orb_113_8 (h : g t = 0) : orb (fun t => t^2 - t - 3) 8 t = 106*t^8 + 112*t^7 - 831*t^6 - 740*t^5 + 2150*t^4 + 1426*t^3 - 2067*t^2 - 725*t + 538 := by
  rw [orb,orb_113_7 (g_double h)]
  unfold g at h
  linear_combination (-67*t^9 + 134*t^8 + 553*t^7 - 972*t^6 - 1603*t^5 + 2167*t^4 + 1942*t^3 - 1566*t^2 - 813*t + 368)*h

set_option maxHeartbeats 900000 in
theorem orb_113_9 (h : g t = 0) : orb (fun t => t^2 - t - 3) 9 t = 113 := by
  rw [orb,orb_113_8 (g_double h)]
  unfold g at h
  linear_combination (106*t^9 - 212*t^8 - 842*t^7 + 1472*t^6 + 2307*t^5 - 3036*t^4 - 2489*t^3 + 1736*t^2 + 677*t - 137)*h

end Fermat519.RealNine
