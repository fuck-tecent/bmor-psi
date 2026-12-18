import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Sieve
namespace Rev23

lemma shift_iff {j t : ℕ} (hj : j < 1450) (ht : t < width) (b : Bool) :
    let d := 2*j+3
    let c := shift b d
    (c ≤ t ∧ d ∣ t-c) ↔ proper (num b t) d := by
  obtain ⟨hc,hl,hv⟩ := shift_ok j hj
  unfold width at ht
  cases b
  · change (shift false (2*j+3) ≤ t ∧ 2*j+3 ∣ t-shift false (2*j+3)) ↔
      (2*j+3 ∣ 2*t+1 ∧ 2*j+3 < 2*t+1)
    have hdiv : 2*j+3 ∣ 2*shift false (2*j+3)+1 := ⟨3,by omega⟩
    constructor
    · rintro ⟨he,ha⟩
      have e : 2*t+1 = 2*(t-shift false (2*j+3))+(2*shift false (2*j+3)+1) := by omega
      exact ⟨e.symm ▸ dvd_add (dvd_mul_of_dvd_right ha _) hdiv,by omega⟩
    · rintro ⟨hh,he⟩
      have w : shift false (2*j+3) ≤ t := by
        by_contra! u
        obtain ⟨r,hr⟩ := hh
        have hr' : r < 3 := by
          by_contra! g
          have := Nat.mul_le_mul_left (2*j+3) g
          omega
        interval_cases r <;> omega
      have hsub := Nat.dvd_sub hh hdiv
      rw [show 2*t+1-(2*shift false (2*j+3)+1)=2*(t-shift false (2*j+3)) by omega] at hsub
      exact ⟨w,odd_cancel j _ hsub⟩
  · change (shift true (2*j+3) ≤ t ∧ 2*j+3 ∣ t-shift true (2*j+3)) ↔
      (2*j+3 ∣ 8408675-2*t ∧ 2*j+3 < 8408675-2*t)
    change 2*j+3 ∣ 8408675-2*shift true (2*j+3) at hv
    constructor
    · rintro ⟨le,hd⟩
      have e : 8408675-2*t=8408675-2*shift true (2*j+3)-2*(t-shift true (2*j+3)) := by omega
      exact ⟨e.symm ▸ Nat.dvd_sub hv (dvd_mul_of_dvd_right hd _),by omega⟩
    · rintro ⟨hh,_⟩
      have lt : shift true (2*j+3) ≤ t := by
        by_contra! hg
        have hsub := Nat.dvd_sub hh hv
        rw [show 8408675-2*t-(8408675-2*shift true (2*j+3))=2*(shift true (2*j+3)-t) by omega] at hsub
        have := Nat.le_of_dvd (by omega : 0 < shift true (2*j+3)-t) (odd_cancel j _ hsub)
        omega
      have hsub := Nat.dvd_sub hv hh
      rw [show 8408675-2*shift true (2*j+3)-(8408675-2*t)=2*(t-shift true (2*j+3)) by omega] at hsub
      exact ⟨lt,odd_cancel j _ hsub⟩
end Rev23
