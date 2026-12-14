import Mathlib
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Parameters
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes

namespace PrimeAP
open PrimePowerAP

abbrev Good (q : ℕ) :=
  q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨
  q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47

theorem modulus_cases {q : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (ho : Odd q) (hp : q.Prime) : Good q := by
  have table : ∀ b : Fin 52, 3 ≤ b.val → Odd b.val → b.val.Prime → Good b.val := by
    decide +kernel
  exact table ⟨q, by omega⟩ h3 ho hp

abbrev seed1048576 : ℕ := 1461503031128142440576798787045083955581731809442

theorem unit1048576 : Edges.Covers 1048576 1 (Edges.unit seed1048576) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 1048576 by norm_num) 12
  have hi := Real.exp_bound' (n := 12) (show (0 : ℝ) ≤ 1 / 1048576 by norm_num)
    (show (1 : ℝ) / 1048576 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (seed1048576 : ℝ) ≤ Edges.scale * Real.exp (1 / 1048576) ∧
    Edges.scale * Real.exp (1 / 1048576) ≤ ((seed1048576 + 1 : ℕ) : ℝ)
  norm_num only [seed1048576, Edges.scale, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]

abbrev seed2097152 : ℕ := 1461502334229356525811540510844591417150708459476

theorem unit2097152 : Edges.Covers 2097152 1 (Edges.unit seed2097152) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2097152 by norm_num) 12
  have hi := Real.exp_bound' (n := 12) (show (0 : ℝ) ≤ 1 / 2097152 by norm_num)
    (show (1 : ℝ) / 2097152 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (seed2097152 : ℝ) ≤ Edges.scale * Real.exp (1 / 2097152) ∧
    Edges.scale * Real.exp (1 / 2097152) ≤ ((seed2097152 + 1 : ℕ) : ℝ)
  norm_num only [seed2097152, Edges.scale, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]

def threshold : ℕ → ℕ
  | 3 => 10520000000000
  | 5 => 9530000000000
  | 7 => 9340000000000
  | 11 => 9280000000000
  | 13 => 9290000000000
  | 17 => 9310000000000
  | 19 => 9320000000000
  | 23 => 9340000000000
  | 29 => 9350000000000
  | 31 => 9350000000000
  | 37 => 9350000000000
  | 41 => 9350000000000
  | 43 => 9350000000000
  | 47 => 9350000000000
  | _ => 0

def rate : ℕ → ℕ+
  | 3 => ⟨2097152, by decide⟩
  | 5 => ⟨1048576, by decide⟩
  | 7 => ⟨524288, by decide⟩
  | 11 => ⟨524288, by decide⟩
  | 13 => ⟨524288, by decide⟩
  | 17 => ⟨262144, by decide⟩
  | 19 => ⟨262144, by decide⟩
  | 23 => ⟨262144, by decide⟩
  | _ => ⟨131072, by decide⟩

def seed : ℕ → ℕ
  | 3 => seed2097152
  | 5 => seed1048576
  | 7 => Edges.seed524288
  | 11 => Edges.seed524288
  | 13 => Edges.seed524288
  | 17 => Edges.seed262144
  | 19 => Edges.seed262144
  | 23 => Edges.seed262144
  | _ => Edges.seed131072

def baseBin : ℕ → ℕ
  | 3 => 7887808
  | 5 => 3943904
  | 7 => 1971952
  | 11 => 1971952
  | 13 => 1971952
  | 17 => 985976
  | 19 => 985976
  | 23 => 985976
  | _ => 492988

def capBin : ℕ → ℕ
  | 3 => 43459838
  | 5 => 21729919
  | 7 => 10864959
  | 11 => 10864959
  | 13 => 10864959
  | 17 => 5432479
  | 19 => 5432479
  | 23 => 5432479
  | _ => 2716239

def startBin : ℕ → ℕ
  | 3 => 57946451
  | 5 => 28973225
  | 7 => 14486612
  | 11 => 14486612
  | 13 => 14486612
  | 17 => 7243306
  | 19 => 7243306
  | 23 => 7243306
  | _ => 3621653

def width : ℕ → ℕ
  | 3 => 22
  | 5 => 23
  | 7 => 24
  | 11 => 24
  | 13 => 24
  | 17 => 25
  | 19 => 25
  | 23 => 25
  | _ => 26

def depth : ℕ → ℕ
  | 3 => 26
  | 5 => 25
  | 7 => 24
  | 11 => 24
  | 13 => 24
  | 17 => 23
  | 19 => 23
  | 23 => 23
  | _ => 22

def gridDepth : ℕ → ℕ
  | 3 => 21
  | 5 => 20
  | 7 => 19
  | 11 => 19
  | 13 => 19
  | 17 => 18
  | 19 => 18
  | 23 => 18
  | _ => 17

def topBin : ℕ → ℕ
  | 3 => 62881633
  | 5 => 31337182
  | 7 => 15658032
  | 11 => 15654653
  | 13 => 15655218
  | 17 => 7828173
  | 19 => 7828454
  | 23 => 7829016
  | 29 => 3914648
  | 31 => 3914648
  | 37 => 3914648
  | 41 => 3914648
  | 43 => 3914648
  | 47 => 3914648
  | _ => 1

def cellCount : ℕ → ℕ
  | 3 => 1233796
  | 5 => 590990
  | 7 => 292856
  | 11 => 292011
  | 13 => 292152
  | 17 => 146217
  | 19 => 146288
  | 23 => 146428
  | 29 => 73249
  | 31 => 73249
  | 37 => 73249
  | 41 => 73249
  | 43 => 73249
  | 47 => 73249
  | _ => 1

def nodeBin (q i : ℕ) : ℕ := startBin q + 4 * i
def node (q i : ℕ) : ℕ := Edges.up (Edges.atIndex (seed q) (nodeBin q i)).1
def baseLength (q : ℕ) : ℕ := capBin q + 1 - baseBin q
def span (q k : ℕ) : ℕ := nodeBin q (cellCount q) + 1 - k * baseBin q

theorem seed_ok {q : ℕ} (hm : Good q) :
    Edges.Covers (rate q) 1 (Edges.unit (seed q)) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact unit2097152
  · exact unit1048576
  · exact Edges.unit524288
  · exact Edges.unit524288
  · exact Edges.unit524288
  · exact Edges.unit262144
  · exact Edges.unit262144
  · exact Edges.unit262144
  · exact Edges.unit131072
  · exact Edges.unit131072
  · exact Edges.unit131072
  · exact Edges.unit131072
  · exact Edges.unit131072
  · exact Edges.unit131072

private def pinsQuick (s n j : ℕ) : Bool :=
  let l := TileEdges.quick s j
  let u := TileEdges.quick s (j + 1)
  Edges.exactEdge l && Edges.exactEdge u &&
    decide (Edges.up l.1 ≤ n) && decide (n < Edges.up u.1)

private theorem pinsQuick_eq (s n j : ℕ) : pinsQuick s n j = Mesh.pins s n j := by
  simp only [pinsQuick, Mesh.pins, TileEdges.quick_eq]

private theorem pin_r20 :
    BinTransfer.logBin ⟨1048576, by decide⟩ 43 = 3943904 ∧
    BinTransfer.logBin ⟨1048576, by decide⟩ 1000000000 = 21729919 ∧
    BinTransfer.logBin ⟨1048576, by decide⟩ 1000000000000 = 28973225 := by
  have h1 : Mesh.pins seed1048576 43 3943904 = true := by rw [← pinsQuick_eq]; decide +kernel
  have h2 : Mesh.pins seed1048576 1000000000 21729919 = true := by rw [← pinsQuick_eq]; decide +kernel
  have h3 : Mesh.pins seed1048576 1000000000000 28973225 = true := by rw [← pinsQuick_eq]; decide +kernel
  exact ⟨Mesh.pins_sound unit1048576 (by decide) h1,
    Mesh.pins_sound unit1048576 (by decide) h2,
    Mesh.pins_sound unit1048576 (by decide) h3⟩

private theorem pin_r21 :
    BinTransfer.logBin ⟨2097152, by decide⟩ 43 = 7887808 ∧
    BinTransfer.logBin ⟨2097152, by decide⟩ 1000000000 = 43459838 ∧
    BinTransfer.logBin ⟨2097152, by decide⟩ 1000000000000 = 57946451 := by
  have h1 : Mesh.pins seed2097152 43 7887808 = true := by rw [← pinsQuick_eq]; decide +kernel
  have h2 : Mesh.pins seed2097152 1000000000 43459838 = true := by rw [← pinsQuick_eq]; decide +kernel
  have h3 : Mesh.pins seed2097152 1000000000000 57946451 = true := by rw [← pinsQuick_eq]; decide +kernel
  exact ⟨Mesh.pins_sound unit2097152 (by decide) h1,
    Mesh.pins_sound unit2097152 (by decide) h2,
    Mesh.pins_sound unit2097152 (by decide) h3⟩

theorem pin_constants {q : ℕ} (hm : Good q) :
    BinTransfer.logBin (rate q) 43 = baseBin q ∧
    BinTransfer.logBin (rate q) 1000000000 = capBin q ∧
    BinTransfer.logBin (rate q) 1000000000000 = startBin q ∧
    BinTransfer.logBin (rate q) (threshold q) = topBin q := by
  have ht : Mesh.pins (seed q) (threshold q) (topBin q) = true := by
    rw [← pinsQuick_eq]
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have ht_pos : 0 < threshold q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have htop := Mesh.pins_sound (seed_ok hm) ht_pos ht
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pin_r21.1, pin_r21.2.1, pin_r21.2.2, htop⟩
  · exact ⟨pin_r20.1, pin_r20.2.1, pin_r20.2.2, htop⟩
  · have hr := Mesh.pin_constants (q := 9) (by decide); exact ⟨hr.1, hr.2.1, hr.2.2.1, htop⟩
  · have hr := Mesh.pin_constants (q := 9) (by decide); exact ⟨hr.1, hr.2.1, hr.2.2.1, htop⟩
  · have hr := Mesh.pin_constants (q := 9) (by decide); exact ⟨hr.1, hr.2.1, hr.2.2.1, htop⟩
  · have hr := Mesh.pin_constants (q := 25) (by decide); exact ⟨hr.1, hr.2.1, hr.2.2.1, htop⟩
  · have hr := Mesh.pin_constants (q := 25) (by decide); exact ⟨hr.1, hr.2.1, hr.2.2.1, htop⟩
  · have hr := Mesh.pin_constants (q := 25) (by decide); exact ⟨hr.1, hr.2.1, hr.2.2.1, htop⟩
  · have hr := Mesh.pin_constants (q := 49) (by decide); exact ⟨hr.1, hr.2.1, hr.2.2.1, htop⟩
  · have hr := Mesh.pin_constants (q := 49) (by decide); exact ⟨hr.1, hr.2.1, hr.2.2.1, htop⟩
  · have hr := Mesh.pin_constants (q := 49) (by decide); exact ⟨hr.1, hr.2.1, hr.2.2.1, htop⟩
  · have hr := Mesh.pin_constants (q := 49) (by decide); exact ⟨hr.1, hr.2.1, hr.2.2.1, htop⟩
  · have hr := Mesh.pin_constants (q := 49) (by decide); exact ⟨hr.1, hr.2.1, hr.2.2.1, htop⟩
  · have hr := Mesh.pin_constants (q := 49) (by decide); exact ⟨hr.1, hr.2.1, hr.2.2.1, htop⟩

theorem endpoints {q : ℕ} (hm : Good q) :
    node q 0 ≤ 1000000000000 ∧ threshold q ≤ node q (cellCount q) ∧
    (node q (cellCount q)) ^ 2 ≤ 1000000000 ^ 3 ∧ node q (cellCount q) < 43 ^ 8 := by
  simp only [node, ← TileEdges.quick_eq]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def wheelQ (q : ℕ) : ℕ :=
  if q ≤ 41 then LogShort.wheel else LogShort.wheel * q

def wheelFactors (q : ℕ) : ℕ :=
  if q ≤ 41 then 13 else 14

theorem modulus_dvd_wheelQ {q : ℕ} (hm : Good q) : q ∣ wheelQ q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem wheelQ_primeFactors_card {q : ℕ} (hm : Good q) :
    (wheelQ q).primeFactors.card = wheelFactors q := by
  have h43 : (LogShort.wheel * 43).primeFactors.card = 14 := by decide +kernel
  have h47 : (LogShort.wheel * 47).primeFactors.card = 14 := by decide +kernel
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact WheelCertificate.wheel_prime_factors
  · exact WheelCertificate.wheel_prime_factors
  · exact WheelCertificate.wheel_prime_factors
  · exact WheelCertificate.wheel_prime_factors
  · exact WheelCertificate.wheel_prime_factors
  · exact WheelCertificate.wheel_prime_factors
  · exact WheelCertificate.wheel_prime_factors
  · exact WheelCertificate.wheel_prime_factors
  · exact WheelCertificate.wheel_prime_factors
  · exact WheelCertificate.wheel_prime_factors
  · exact WheelCertificate.wheel_prime_factors
  · exact WheelCertificate.wheel_prime_factors
  · exact h43
  · exact h47

def denominator (q : ℕ) : ℕ :=
  if q ≤ 41 then 304250263527210 * q.totient else 304250263527210 * q

noncomputable def rho (q : ℕ) : ℝ :=
  (Rank.numerator : ℝ) / denominator q

def errNum : ℕ → ℕ
  | 3 => 8032876807946760
  | 5 => 15334883132599800
  | 7 => 17160384713763060
  | 11 => 39674904214776600
  | 13 => 54034176951604080
  | 17 => 70099930567497600
  | 19 => 166851514369150380
  | 23 => 79227438473313900
  | 29 => 185715030707837400
  | 31 => 188757533343109500
  | 37 => 205187047573578840
  | 41 => 191800035978381600
  | 43 => 266949851069602470
  | 47 => 305589634537558140
  | _ => 0

noncomputable def endpointError (q : ℕ) : ℝ := (errNum q : ℝ) / denominator q

noncomputable def uniform : ℕ → ℝ
  | 3 => 78969952 / 323323
  | 5 => 71973024 / 323323
  | 7 => 81344992 / 323323
  | 11 => 403623456 / 1616615
  | 13 => 76654880 / 323323
  | 17 => 97006464 / 323323
  | 19 => 88399712 / 323323
  | 23 => 84999136 / 391391
  | 29 => 125639968 / 493493
  | 31 => 144632352 / 527527
  | 37 => 135175136 / 629629
  | 41 => 193308032 / 697697
  | 43 => 377770048 / 731731
  | 47 => 439581440 / 799799
  | _ => 0

def allowance : ℕ → ℕ
  | 3 => 339
  | 5 => 310
  | 7 => 345
  | 11 => 346
  | 13 => 331
  | 17 => 415
  | 19 => 396
  | 23 => 302
  | 29 => 362
  | 31 => 387
  | 37 => 305
  | 41 => 386
  | 43 => 709
  | 47 => 755
  | _ => 0

def fac (q : ℕ) := Center.F * denominator q
def den (q : ℕ) := 840 * (rate q : ℕ) * fac q

end PrimeAP
