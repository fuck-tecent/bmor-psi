import Mathlib
namespace TFace

private lemma gcd60 {p q : ℤ} (hp : 0 < p.natAbs) (hq : 0 < q.natAbs)
    (ub : p.natAbs + q.natAbs ≤ 10) : (Int.gcd p q : ℤ) ∣ 60 := by
  have hg : 0 < Int.gcd p q := Nat.gcd_pos_of_pos_left q.natAbs hp
  have x : Int.gcd p q ≤ p.natAbs := Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _)
  have y : Int.gcd p q ≤ q.natAbs := Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)
  have hb : Int.gcd p q ≤ 5 := by omega
  generalize Int.gcd p q = g at *
  interval_cases g <;> decide

lemma unitKill {h p q x y u v : ℤ} (hp : 0 < p.natAbs) (hq : 0 < q.natAbs)
    (ub : p.natAbs + q.natAbs ≤ 10) (dv : h ∣ q*y-p*x) (eq : p*u = q*v) :
    h ∣ 60 * (u*y - v*x) := by
  have hg : h ∣ (Int.gcd p q : ℤ) * (u*y-v*x) := by
    rw [Int.gcd_eq_gcd_ab]
    convert dvd_mul_of_dvd_right dv (v * Int.gcdA p q + u * Int.gcdB p q) using 1
    linear_combination (Int.gcdA p q*y + Int.gcdB p q*x)*eq
  obtain ⟨z,hz⟩ := gcd60 hp hq ub
  rw [hz,mul_right_comm]
  exact dvd_mul_of_dvd_left hg z

lemma unitGather {h : ℕ} {a : Fin 10 → ℕ} {R z : Fin 10 → ℤ}
    (hb : (∑ i, z i * R i) = 1)
    (hd : ∀ i j, (h:ℤ) ∣ 60 * (R i*a j - R j*a i)) :
    ∃ r : ℤ, ∀ j, (h:ℤ) ∣ 60*a j - R j*r := by
  refine ⟨∑ i, z i * 60 * a i,fun j => ?_⟩
  have dt : (h:ℤ) ∣ ∑ i, z i * (60 * (R i * a j - R j * a i)) :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hd i j) _
  have e : (60:ℤ)*a j = (∑ i, z i * R i) * (60 * a j) := by rw [hb,one_mul]
  rw [e,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  convert dt using 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma unitIntegral {P Q : Fin 10 → ℤ} {m : ℕ} (hm : 0 < m) (hu : m ≤ 60)
    (hs : ∀ i, 0 < (P i).natAbs ∧ (P i).natAbs ≤ (Q i).natAbs ∧
      (P i).natAbs + (Q i).natAbs ≤ 10)
    (hd : ∀ i, (Q i).natAbs ∣ m * (P i).natAbs) :
    ∃ s : Fin 10 → ℤ, (∀ i, 0 < (s i).natAbs ∧ (s i).natAbs ≤ 60) ∧
      ∀ i, (m:ℤ) * P i = Q i * s i := by
  have e (i) : Q i ∣ (m:ℤ)*P i := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using hd i
  choose s he using e
  refine ⟨s,fun i => ?_,he⟩
  obtain ⟨hp,hl,_⟩ := hs i
  have eq := congrArg Int.natAbs (he i)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at eq
  constructor
  · exact Nat.pos_of_mul_pos_left (eq ▸ Nat.mul_pos hm hp : 0 < (Q i).natAbs * (s i).natAbs)
  · apply Nat.le_of_mul_le_mul_left _ (hp.trans_le hl)
    rw [← eq, mul_comm]
    exact Nat.mul_le_mul hl hu

end TFace
