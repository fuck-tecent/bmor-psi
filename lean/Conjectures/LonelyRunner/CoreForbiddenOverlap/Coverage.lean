import Conjectures.LonelyRunner.CoreForbiddenOverlap.Ratios
import Conjectures.LonelyRunner.CoreForbiddenOverlap.Large

namespace CoreOverlap

theorem some_shared {a b c m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ 4)
    (hp : Nat.gcd (Nat.gcd a b) c = 1)
    (h : m ≤ Nat.gcd a b ∨ m ≤ Nat.gcd a c ∨ m ≤ Nat.gcd b c) :
    (m:ℝ)*three a b c ≤ both a b ∨ (m:ℝ)*three a b c ≤ both a c ∨
    (m:ℝ)*three a b c ≤ both b c := by
  obtain ⟨h₁,h₂,h₃⟩ := shared_bounds hm hm' hp
  exact h.imp h₁ (Or.imp h₂ h₃)

theorem two_high {a b c m : ℕ} {t : ℝ}
    (hmt : (m = 2 ∧ t = 7/750) ∨ (m = 3 ∧ t = 21/2500))
    (hs : (m:ℝ)*three a b c ≤ both a b ∨ (m:ℝ)*three a b c ≤ both a c ∨
      (m:ℝ)*three a b c ≤ both b c)
    (h₁ : t ≤ both a b ∨ t ≤ both a c)
    (h₂ : t ≤ both a b ∨ t ≤ both b c)
    (h₃ : t ≤ both a c ∨ t ≤ both b c) : adequate a b c := by
  obtain ⟨hxy,hxz,hyz⟩ := topTwo_pairs a b c
  have hx : both a b + t ≤ topTwo a b c := by rcases h₃ with h|h <;> linarith
  have hy : both a c + t ≤ topTwo a b c := by rcases h₂ with h|h <;> linarith
  have hz : both b c + t ≤ topTwo a b c := by rcases h₁ with h|h <;> linarith
  have ht : 2*t ≤ topTwo a b c := by rcases h₁ with h|h <;> linarith
  have hm : (m:ℝ)*three a b c + t ≤ topTwo a b c := by
    rcases hs with h|h|h <;> linarith
  have hl : 3/190 ≤ topTwo a b c := by
    rcases hmt with ⟨_,rfl⟩|⟨_,rfl⟩ <;> linarith only [ht]
  refine ⟨hl.trans (topTwo_credit a b c),Or.inr (Or.inl ?_)⟩
  rw [gain_eq]
  rcases hmt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at hm <;> linarith only [hm,ht]

theorem shared_class {a b c m : ℕ} {t : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hp : Nat.gcd (Nat.gcd a b) c = 1)
    (hn : pairwiseOne a b c ≠ true)
    (hm : (m = 2 ∧ t = 7/750 ∧ Nat.gcd a b ≤ 2 ∧ Nat.gcd a c ≤ 2 ∧
        Nat.gcd b c ≤ 2) ∨ (m = 3 ∧ t = 21/2500))
    (hg : m ≤ Nat.gcd a b ∨ m ≤ Nat.gcd a c ∨ m ≤ Nat.gcd b c) :
    adequate a b c := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  by_cases h₁ : t ≤ both a b ∨ t ≤ both a c
  · by_cases h₂ : t ≤ both a b ∨ t ≤ both b c
    · by_cases h₃ : t ≤ both a c ∨ t ≤ both b c
      · have ht : (m = 2 ∧ t = 7/750) ∨ (m = 3 ∧ t = 21/2500) :=
          hm.imp (fun h => ⟨h.1,h.2.1⟩) id
        have hh : 2 ≤ m ∧ m ≤ 4 := by rcases ht with ⟨e,_⟩|⟨e,_⟩ <;> omega
        exact two_high ht (some_shared hh.1 hh.2 hp hg) h₁ h₂ h₃
      obtain ⟨hl,hr⟩ := not_or.mp h₃
      rw [both_comm] at hl hr
      refine two_low ha hab hbc hp hn hc ha hab (hab.trans hbc).ne' hbc.ne'
        (by simp [sortedThree,hab.le,hbc.not_ge,(hab.trans hbc).not_ge])
        ?_ (lt_of_not_ge hl) (lt_of_not_ge hr)
      rw [Nat.gcd_comm c a, Nat.gcd_comm c b]
      exact hm.imp (fun h => ⟨h.2.1,h.2.2.2⟩) (fun h => h.2)
    obtain ⟨hl,hr⟩ := not_or.mp h₂
    rw [both_comm] at hl
    refine two_low ha hab hbc hp hn hb ha (hab.trans hbc) hab.ne' hbc.ne
      (by simp [sortedThree,hab.not_ge,hbc.le]) ?_ (lt_of_not_ge hl) (lt_of_not_ge hr)
    rw [Nat.gcd_comm b a]
    exact hm.imp (fun h => ⟨h.2.1,h.2.2.1,h.2.2.2.2⟩) (fun h => h.2)
  obtain ⟨hl,hr⟩ := not_or.mp h₁
  exact two_low ha hab hbc hp hn ha hb hbc hab.ne (hab.trans hbc).ne
    (by simp [sortedThree,hab.le,hbc.le])
    (hm.imp (fun h => ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩) (fun h => h.2))
    (lt_of_not_ge hl) (lt_of_not_ge hr)

theorem adequate_primitive {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hp : Nat.gcd (Nat.gcd a b) c = 1) :
    adequate a b c := by
  by_cases hn : pairwiseOne a b c = true
  · exact coprime_all ha hab hbc hn
  by_cases hg : 3 ≤ Nat.gcd a b ∨ 3 ≤ Nat.gcd a c ∨ 3 ≤ Nat.gcd b c
  · exact shared_class (t:=21/2500) ha hab hbc hp hn (Or.inr ⟨rfl,rfl⟩) hg
  have hg' : 2 ≤ Nat.gcd a b ∨ 2 ≤ Nat.gcd a c ∨ 2 ≤ Nat.gcd b c := by
    by_contra h
    have ga := Nat.gcd_pos_of_pos_left b ha
    have gb := Nat.gcd_pos_of_pos_left c ha
    have gc := Nat.gcd_pos_of_pos_left c (ha.trans hab)
    apply hn
    unfold pairwiseOne
    exact decide_eq_true (by omega)
  exact shared_class (t:=7/750) ha hab hbc hp hn (Or.inl ⟨rfl,rfl,by omega⟩) hg'

def special (a b c : ℕ) : Prop := a+b = c ∨ primitive a b c ∈ exceptions

theorem normalize_three {a b c : ℕ} (ha : 0 < a) :
    ∃ g u v w : ℕ, 0 < g ∧ 0 < u ∧ g*u = a ∧ g*v = b ∧ g*w = c ∧
      Nat.gcd (Nat.gcd u v) w = 1 ∧ primitive a b c = (u,v,w) := by
  let g := Nat.gcd (Nat.gcd a b) c
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have hg' : g ∣ Nat.gcd a b := Nat.gcd_dvd_left _ _
  have ga : g ∣ a := hg'.trans (Nat.gcd_dvd_left _ _)
  have gb : g ∣ b := hg'.trans (Nat.gcd_dvd_right _ _)
  have gc : g ∣ c := Nat.gcd_dvd_right _ _
  have ea := Nat.mul_div_cancel' ga
  have eb := Nat.mul_div_cancel' gb
  have ec := Nat.mul_div_cancel' gc
  refine ⟨g,a/g,b/g,c/g,hg,Nat.div_pos (Nat.le_of_dvd ha ga) hg,ea,eb,ec,?_,rfl⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← Nat.gcd_mul_left,← Nat.gcd_mul_left,ea,eb,ec,mul_one]

theorem triple_result {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    3/190 ≤ credit a b c ∧ (special a b c ∨ 7/500 ≤ gain a b c) := by
  obtain ⟨g,u,v,w,hg,hu,rfl,rfl,rfl,hp,he⟩ := normalize_three (b:=b) (c:=c) ha
  have huv : u < v := lt_of_mul_lt_mul_left hab hg.le
  have hvw : v < w := lt_of_mul_lt_mul_left hbc hg.le
  obtain ⟨hd,h⟩ := adequate_primitive hu huv hvw hp
  rw [credit_scale hg,gain_scale hg,special,he]
  refine ⟨hd,?_⟩
  rcases h with h|h|h
  · exact Or.inl (Or.inl (by rw [← Nat.mul_add,h]))
  · exact Or.inr h
  · exact Or.inl (Or.inr h)

theorem exceptions_iff (a b c : ℕ) :
    (a,b,c) ∈ exceptions ↔ 0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1 ∧
      a+b ≠ c ∧ gain a b c < 7/500 := by
  constructor
  · intro h
    obtain ⟨ha,hab,hbc,_,hp,hs,hg⟩ := listed_props h
    exact ⟨ha,hab,hbc,by rw [hp,Nat.gcd_one_left],hs,hg⟩
  · rintro ⟨ha,hab,hbc,hp,hs,hg⟩
    exact ((adequate_primitive ha hab hbc hp).2.resolve_left hs).resolve_left hg.not_ge

end CoreOverlap
