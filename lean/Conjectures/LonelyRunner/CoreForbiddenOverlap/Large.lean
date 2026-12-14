import Conjectures.LonelyRunner.CoreForbiddenOverlap.Checks
import Conjectures.LonelyRunner.CoreForbiddenOverlap.Box

namespace CoreOverlap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem residues_verified : residuesCheck = true := by
  decide +kernel

theorem residue_info {r : ℕ} (hr : r < 20) :
    ((List.range' 1 20).all fun u =>
      decide (bump (u % 20 + 20 - r) ≤ bump (u+r) + kOne r*u)) = true ∧
    ((List.range' 5 20).all fun u =>
      decide (bump (u % 20 + 20 - r) ≤ bump (u+r) + kFive r*u)) = true ∧
    5*(kOne r+kFive r) + 200*((120+r+19)/20) ≤ 12*(120+r) ∧
    120*(120+r) + 19*(kOne r+kFive r) ≤ 19*(8*(120+r)) := by
  have h := List.all_eq_true.mp residues_verified r (List.mem_range.mpr hr)
  simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

theorem basic_bound {j v c k : ℕ} (hv : j ≤ v)
    (h : ((List.range' j 20).all fun u =>
      decide (bump (u % 20 + 20 - c % 20) ≤ bump (u + c % 20) + k*u)) = true) :
    4*v*c ≤ basic v c + k*v := by
  let u := j + (v-j) % 20
  have hu : u ∈ List.range' j 20 := memStep.mpr (by unfold u; omega)
  have huv : u ≤ v := by unfold u; omega
  have hm : u % 20 = v % 20 := by unfold u; omega
  have hb : bump (u + c % 20) = bump (v+c) := by
    have he : (u+c % 20) % 20 = (v+c) % 20 := by omega
    unfold bump
    rw [he]
  have h' := of_decide_eq_true (List.all_eq_true.mp h u hu)
  rw [hm,hb] at h'
  have hle := Nat.mul_le_mul_left k huv
  unfold basic
  omega

theorem pair_lower {v c k : ℕ} (hv : 0 < v) (hc : 0 < c)
    (hp : v.Coprime c) (h : 4*v*c ≤ basic v c + k*v) :
    4*(c:ℝ) ≤ 400*c*both v c + k := by
  have h' : 4*(v:ℝ)*c ≤ basic v c + (k:ℝ)*v := by exact_mod_cast h
  rw [← both_basic hv hc hp] at h'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (v:ℝ))
  linarith only [h']

theorem large_constants {c : ℕ} (hc : 120 ≤ c) :
    5*((kOne (c % 20):ℝ) + kFive (c % 20)) + 200*(((c+19)/20:ℕ):ℝ) ≤ 12*c ∧
    120*(c:ℝ) + 19*((kOne (c % 20):ℝ) + kFive (c % 20)) ≤ 19*(8*c) := by
  obtain ⟨_,_,h₁,h₂⟩ := residue_info (Nat.mod_lt c (by decide : 0 < 20))
  have hd : (c+19)/20 = (120+c % 20+19)/20 + (c/20-6) := by
    rw [← Nat.add_mul_div_left _ _ (by decide : 0 < 20)]
    congr 1
    omega
  have h₃ : 5*(kOne (c % 20)+kFive (c % 20)) + 200*((c+19)/20) ≤ 12*c := by omega
  have h₄ : 120*c + 19*(kOne (c % 20)+kFive (c % 20)) ≤ 19*(8*c) := by omega
  exact ⟨by exact_mod_cast h₃,by exact_mod_cast h₄⟩

theorem three_upper {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hac : a.Coprime c) (hn : a+b ≠ c) :
    10*(c:ℝ)*three a b c ≤ (((c+19)/20 : ℕ):ℝ) := by
  have ht : (overlap a b c:ℝ) ≤ 2*(a:ℝ)*b*(((c+19)/20:ℕ):ℝ) := by
    exact_mod_cast overlap_square ha hab hbc hac hn
  rw [← three_overlap ha hab hbc] at ht
  have hb := ha.trans hab
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(a:ℝ)*b)
  linarith only [ht]

theorem tiny_pair {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < 5)
    (hp : a.Coprime b) : 1/40 ≤ both a b := by
  have h : ∀ x y : Fin 5, 0 < x.val → x.val < y.val → Nat.gcd x.val y.val = 1 →
      10*x.val*y.val ≤ basic x.val y.val := by decide +kernel
  have he : 10*(a:ℝ)*b ≤ (basic a b:ℝ) := by
    exact_mod_cast h ⟨a,hab.trans hb⟩ ⟨b,hb⟩ ha hab hp.gcd_eq_one
  rw [← both_basic ha (ha.trans hab) hp] at he
  have hb' := ha.trans hab
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 400*(a:ℝ)*b)
  linarith only [he]

theorem coprime_large {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : a.Coprime b) (hq : a.Coprime c) (hr : b.Coprime c)
    (hc : 120 ≤ c) : adequate a b c := by
  by_cases hb : b < 5
  · have hg := (tiny_pair ha hab hb hp).trans (gain_pairs a b c).1
    have hd := gain_credit a b c
    exact ⟨by linarith,Or.inr (Or.inl (by linarith))⟩
  have hc' : 0 < c := by omega
  have hc'' : 0 < (c:ℝ) := by positivity
  obtain ⟨h₁,h₂,_,_⟩ := residue_info (Nat.mod_lt c (by decide : 0 < 20))
  have hl := pair_lower ha hc' hq (basic_bound ha h₁)
  have hm := pair_lower (ha.trans hab) hc' hr (basic_bound (le_of_not_gt hb) h₂)
  obtain ⟨hk,hl'⟩ := large_constants hc
  have hw := mul_le_mul_of_nonneg_left (topTwo_pairs a b c).2.2 hc''.le
  constructor
  · apply le_trans _ (topTwo_credit a b c)
    apply le_of_mul_le_mul_left _ hc''
    linarith only [hl,hm,hl',hw]
  · by_cases hn : a+b = c
    · exact Or.inl hn
    refine Or.inr (Or.inl ?_)
    rw [gain_eq]
    apply le_of_mul_le_mul_left _ hc''
    linarith only [hl,hm,hk,hw,three_upper ha hab hbc hq hn]

theorem pair_screen {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hq : a.Coprime c) (hr : b.Coprime c) (h : safePair b c = true) :
    adequate a b c := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hb' : 0 < (b:ℝ) := by positivity
  have hp : 0 < (b:ℝ)*c := by positivity
  have hr' := both_basic hb hc hr
  have hi := (residue_info (Nat.mod_lt c (by decide : 0 < 20))).1
  have hq' := mul_le_mul_of_nonneg_left (pair_lower ha hc hq (basic_bound ha hi)) hb'.le
  have hw := mul_le_mul_of_nonneg_left (topTwo_pairs a b c).2.2 hp.le
  simp only [safePair,decide_eq_true_eq] at h
  have hd : 120*((b:ℝ)*c) + 19*((kOne (c % 20):ℝ)*b) ≤ 19*(4*(b:ℝ)*c + basic b c) := by
    exact_mod_cast h.1
  have hs : 28*((b:ℝ)*c) + 200*b*(((c+19)/20:ℕ):ℝ) + 5*((kOne (c % 20):ℝ)*b) ≤
      5*(4*(b:ℝ)*c + basic b c) := by
    exact_mod_cast h.2
  constructor
  · apply le_trans _ (topTwo_credit a b c)
    apply le_of_mul_le_mul_left _ hp
    linarith only [hr',hq',hw,hd]
  · by_cases hn : a+b = c
    · exact Or.inl hn
    refine Or.inr (Or.inl ?_)
    rw [gain_eq]
    have ht := mul_le_mul_of_nonneg_left (three_upper ha hab hbc hq hn) hb'.le
    apply le_of_mul_le_mul_left _ hp
    linarith only [hr',hq',hw,hs,ht]

theorem coprime_all {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h : pairwiseOne a b c = true) : adequate a b c := by
  have hh : Nat.gcd a b = 1 ∧ Nat.gcd a c = 1 ∧ Nat.gcd b c = 1 := of_decide_eq_true h
  by_cases hc : c < 120
  · have hp : Nat.gcd (Nat.gcd a b) c = 1 := by rw [hh.1,Nat.gcd_one_left]
    have h' := List.all_eq_true.mp (boxChecked c hc) b (memStep.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h'
    rcases h' with ((ht|ht)|ht)|ht
    · have hg := (tiny_pair ha hab ht hh.1).trans (gain_pairs a b c).1
      have hd := gain_credit a b c
      exact ⟨by linarith,Or.inr (Or.inl (by linarith))⟩
    · exact (ht hh.2.2).elim
    · exact pair_screen ha hab hbc hh.2.1 hh.2.2 ht
    · have h'' := List.all_eq_true.mp ht a (memStep.mpr (by omega))
      have he : okTest true a b c = true := by simpa only [h,Bool.not_true,Bool.false_or] using h''
      exact ok_sound ha hab hbc hp (fun _ => hh.2.1) he
  · exact coprime_large ha hab hbc hh.1 hh.2.1 hh.2.2 (le_of_not_gt hc)

end CoreOverlap
