import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Extraction
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccCellIntegral

open Finset OC OC.Grid MeasureTheory
noncomputable section
namespace Wedge717.Pack

variable {n d j k : ℕ} {x : ℝ}

theorem bot_le (hn : 0 < n) (_hj : j ≤ 4) (hx : x ∈ band j) :
    (bot n j : ℝ) ≤ n*x ∧ n*x < (hi n j:ℝ) / 96000 := by
  obtain ⟨hl,hu⟩ := hx
  have hb := Nat.div_mul_le_self (n*(endpoints[j]?.getD 0)) 96000
  have hb' : (bot n j:ℝ)*96000 ≤ (n:ℝ) * (endpoints[j]?.getD 0:ℕ) := by
    unfold bot
    exact_mod_cast hb
  unfold edge at hl hu
  unfold hi
  rw [Nat.cast_mul]
  constructor
  · linarith only [hb',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]
  · exact (mul_lt_mul_of_pos_left hu (by positivity : (0:ℝ)<n)).trans_eq
      (mul_div_assoc _ _ _).symm

theorem round {u t : ℕ} {y : ℝ} (hu : 0 < u) (h : (u:ℝ) ≤ y) :
    (t:ℝ) ≤ ((↑(t/u+1 : ℕ)):ℝ) * y := by
  have ht : t < (t/u+1)*u := Nat.lt_mul_div_succ t hu |>.trans_eq (mul_comm ..)
  exact (Nat.cast_le.mpr ht.le).trans (by rw [Nat.cast_mul]; gcongr)

theorem bot_pos (hn : 100 ≤ n) (hj : j ≤ 4) : 1 ≤ bot n j := by
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 96000)).mpr
  have hh : 8640 ≤ endpoints[j]?.getD 0 := by
    interval_cases j <;> norm_num [endpoints]
  exact le_trans (by norm_num : 1*96000 ≤ 100*8640) (Nat.mul_le_mul hn hh)

theorem w_bound (hn : 100 ≤ n) (hj : j ≤ 4) (hx : x ∈ band j)
    (hl : (k:ℝ) ≤ n*x) (hu : (n:ℝ)*x < k+1) :
    1/x ≤ (n:ℝ) * w n j k / S := by
  obtain ⟨h₁,h₂⟩ := bot_le (by omega : 0 < n) hj hx
  have hb : bot n j ≤ k := by apply Nat.le_of_lt_succ; exact_mod_cast (show (bot n j : ℝ) < ((k+1:ℕ):ℝ) by
    push_cast; linarith)
  have hk : k*96000 < hi n j := by
    exact_mod_cast (show (k:ℝ)*96000 < (hi n j:ℝ) by linarith)
  have hp : 0 < x := by linarith [(band_bounds hj hx).1]
  rw [w,ite_eq_left ⟨hb,hk⟩,div_le_div_iff₀ hp (by norm_num [S] : (0:ℝ)<S),one_mul]
  exact (round (t:=S) ((bot_pos hn hj).trans hb) hl).trans_eq (by ring)

theorem last_bound (hn : 100 ≤ n) (hj : j ≤ 4) (hx : x ∈ band j)
    (hl : (k-d:ℕ) ≤ (n:ℝ)*x) (hu : (n:ℝ)*x ≤ k) :
    1/x ≤ (lastW d n j k:ℝ)/S := by
  obtain ⟨h₁,h₂⟩ := bot_le (by omega : 0 < n) hj hx
  have hb : bot n j ≤ k := Nat.cast_le.mp (h₁.trans hu)
  have hk : (k-d)*96000 < hi n j := by
    exact_mod_cast (show ((k-d:ℕ):ℝ)*96000 < (hi n j:ℝ) by linarith)
  have hp : 0 < x := by linarith [(band_bounds hj hx).1]
  rw [lastW,ite_eq_left ⟨hb,hk⟩,div_le_div_iff₀ hp (by norm_num [S] : (0:ℝ)<S),one_mul]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<n)
  have hv : ((max (bot n j) (k-d):ℕ):ℝ) ≤ n*x := by rw [Nat.cast_max]; exact max_le h₁ hl
  rw [← Nat.cast_mul]
  exact (round (t:=n*S) ((bot_pos hn hj).trans (le_max_left ..)) hv).trans_eq (by ring)

def height (n : ℕ) (g : Fin (d+1) → ℕ) (i : Fin d → ℕ) : ℝ :=
  (n:ℝ)^d * pay n g i / (S:ℝ)^(d+1)

theorem covers (hn : 100 ≤ n) {g : Fin (d+1) → ℕ} (hg : ∀ i, g i ≤ 4)
    {t : Fin d → ℝ} (ht : t ∈ region g) {i : Fin d → ℕ} (hi : t ∈ rect n i) :
    density t ≤ height n g i := by
  have hp : (0:ℝ) < n := by positivity
  have hr (j : Fin d) : (i j : ℝ) ≤ n*t j ∧ (n:ℝ)*t j < i j + 1 := by
    have h := hi j (Set.mem_univ j)
    rw [mul_comm]
    exact ⟨(div_le_iff₀ hp).mp h.1,(lt_div_iff₀ hp).mp h.2⟩
  have hb : (indexSum i:ℝ) ≤ n * ∑ j, t j := by
    rw [indexSum,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun j _ => (hr j).1
  have hu : (n:ℝ) * ∑ j, t j ≤ (indexSum i:ℝ)+d := by
    rw [mul_sum,indexSum,Nat.cast_sum]
    simpa [sum_add_distrib] using sum_le_sum (s:=univ) fun j _ => (hr j).2.le
  have hz : 0 ≤ (n:ℝ)*lastExp t :=
    mul_nonneg hp.le ((by norm_num : (0:ℝ) ≤ 0.09).trans (band_bounds (hg _) ht.2).1)
  have hle : indexSum i ≤ n := Nat.cast_le.mp (show (indexSum i:ℝ) ≤ n by
    unfold lastExp at hz; linarith)
  have hl : ((n-indexSum i-d:ℕ):ℝ) ≤ n*lastExp t := by
    rcases le_total d (n-indexSum i) with h|h
    · rw [Nat.cast_sub h,Nat.cast_sub hle,lastExp]; linarith
    · simpa only [Nat.sub_eq_zero_of_le h,Nat.cast_zero] using hz
  have hu' : (n:ℝ)*lastExp t ≤ ((n-indexSum i:ℕ):ℝ) := by
    rw [Nat.cast_sub hle,lastExp]; linarith
  have hm := last_bound hn (hg _) ht.2 hl hu'
  have hw (j : Fin d) := w_bound hn (hg _) (ht.1 j) (hr j).1 (hr j).2
  refine (mul_le_mul (prod_le_prod₀ (s:=univ) (fun j _ => one_div_nonneg.mpr
    ((by norm_num : (0:ℝ) ≤ 0.09).trans (region_coord_bounds hg ht j).1))
    (fun j _ => hw j)) hm (one_div_nonneg.mpr
      ((by norm_num : (0:ℝ) ≤ 0.09).trans (band_bounds (hg _) ht.2).1))
      (by positivity)).trans_eq ?_
  simp only [height,pay,ite_eq_left hle,Nat.cast_mul,Nat.cast_prod,prod_div_distrib,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_succ]
  ring

end Wedge717.Pack
end
