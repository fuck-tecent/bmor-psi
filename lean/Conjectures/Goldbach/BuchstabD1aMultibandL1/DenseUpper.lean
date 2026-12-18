import Conjectures.Goldbach.BuchstabD1aMultibandL1.Dense

/- Adapted from Goldbach-Proofs contributors, BuchstabD1a1717GrhThreshold, Apache-2.0. -/
open Finset OC OC.Grid MeasureTheory
open private OC.Grid.rect_measure from Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccCellIntegral
noncomputable section
namespace Wedge717.Pack.Dense
private theorem digit {ι : Type*} (s : Finset ι) (a t : ι → ℕ)
    {b n : ℕ} (hn : 0 < n) (hb : ∑ i ∈ s, a i < b) :
    (∑ i ∈ s, if t i = n then a i else 0) =
    ((∑ i ∈ s, a i * b^(t i)) / b^n) % b := by
  let x := fun i => if t i < n then a i * b^(t i) else 0
  let y := fun i => if t i = n then a i else 0
  let z := fun i => if n < t i then a i * b^(t i - (n+1)) else 0
  have bp : 0 < b := Nat.zero_lt_of_lt hb
  have eq : (∑ i ∈ s, a i * b^(t i)) =
      (∑ i ∈ s, x i) + b^n * ((∑ i ∈ s, y i) + b * ∑ i ∈ s, z i) := by
    rw [mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (t i) n with h|h|h
    · simp [x,y,z,h,h.ne,not_lt.mpr h.le]
    · simp [x,y,z,h,mul_comm]
    · simp only [x,y,z,if_pos h,if_neg h.ne',if_neg (not_lt.mpr h.le),zero_add]
      conv => lhs; rw [← Nat.add_sub_of_le h, pow_add, pow_succ]
      ring
  have hy : ∑ i ∈ s, y i < b := lt_of_le_of_lt (sum_le_sum (fun i _ => by
    dsimp [y]; split <;> simp)) hb
  have hx : ∑ i ∈ s, x i < b^n := by
    calc
      _ ≤ ∑ i ∈ s, a i * b^(n-1) := by
        apply sum_le_sum
        intro i _
        dsimp [x]
        split
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp (by omega))
        · exact Nat.zero_le _
      _ < b*b^(n-1) := by rw [← sum_mul]; exact Nat.mul_lt_mul_of_pos_right hb (by positivity)
      _ = b^n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [eq,Nat.add_mul_div_left _ _ (pow_pos bp n),Nat.div_eq_of_lt hx,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]


variable {d : ℕ}
theorem packed_spec {n : ℕ} (hn : 0 < n) (hu : n ≤ 48000) (g : Fin (d+1) → ℕ) :
    ∑ i ∈ cells d n, pay n g i = extract d n (packed n g) := by
  let s := cells d n ×ˢ range (n+1)
  let a := fun p : (Fin d → ℕ) × ℕ =>
    (∏ j, w n (g j.castSucc) (p.1 j)) * lastW d n (g (Fin.last d)) p.2
  let t := fun p : (Fin d → ℕ) × ℕ => indexSum p.1 + p.2
  have eq : packed n g = ∑ p ∈ s, a p * base d ^ t p := by
    simp only [packed,block,tailBlock,tree_sum,zero_add]
    rw [prod_univ_sum,sum_mul,sum_product]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [a,t,indexSum,prod_mul_distrib,← prod_pow_eq_pow_sum,pow_add]
    ring
  have hcap : ∑ p ∈ s, a p < base d := by
    have hw (j : ℕ) : (∑ i ∈ range n, w n j i) < 2^64 := by
      refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => S+1) fun i _ => ?_) ?_
      · unfold w
        split
        · exact Nat.succ_le_succ (Nat.div_le_self _ _)
        · exact Nat.zero_le _
      · rw [sum_const,smul_eq_mul,card_range]
        unfold S
        omega
    have hl : (∑ i ∈ range (n+1), lastW d n (g (Fin.last d)) i) < 2^64 := by
      refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => 48000*S+1) fun i _ => ?_) ?_
      · unfold lastW
        split
        · exact Nat.succ_le_succ ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ hu))
        · exact Nat.zero_le _
      · rw [sum_const,smul_eq_mul,card_range]
        unfold S
        omega
    unfold s a cells base
    rw [sum_product]
    simp_rw [← mul_sum]
    rw [← sum_mul,← prod_univ_sum,pow_succ]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left hl (by positivity : 0 < (2^64:ℕ)^d))
    apply Nat.mul_le_mul_right
    exact (Finset.prod_le_prod' (fun j _ => (hw (g j.castSucc)).le)).trans_eq (by simp)
  rw [extract,eq,← digit s a t hn hcap,sum_product]
  apply sum_congr rfl
  intro i _
  dsimp only [pay,t,a]
  split
  next h =>
    rw [sum_eq_single_of_mem (n-indexSum i) (mem_range.mpr (by omega))]
    · rw [if_pos (Nat.add_sub_of_le h)]
    · intro k _ hne
      rw [if_neg (by omega)]
  next h =>
    symm
    exact sum_eq_zero fun k _ => if_neg (by omega)


variable {n d j k : ℕ} {x : ℝ}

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

theorem grid_bound {n d : ℕ} (hn : 100 ≤ n) (hu : n ≤ 48000)
    {g : Fin (d+1) → ℕ} (hg : ∀ i, g i ≤ 4) :
    mass g ≤ (extract d n (packed n g) : ℝ) / (S:ℝ)^(d+1) := by
  have hp : 0 < n := by omega
  let F := fun i : Fin d → ℕ => (rect n i).indicator (fun _ => height n g i)
  have hf (i) : Integrable (F i) :=
    (integrable_indicator_iff (OC.Grid.rect_measure hp i).1).mpr
      (integrableOn_const (OC.Grid.rect_measure hp i).2.1)
  have hnneg (t : Fin d → ℝ) (i) : 0 ≤ F i t := by
    unfold F Set.indicator height
    split <;> positivity
  rw [mass,← integral_indicator (measurableSet_region g)]
  calc
    _ ≤ ∫ t, ∑ i ∈ cells d n, F i t := by
      refine integral_mono ((integrableOn_density hg).integrable_indicator
        (measurableSet_region g)) (integrable_finsetSum _ (fun i _ => hf i)) ?_
      intro t
      by_cases ht : t ∈ region g
      · have hcube : InCube t := fun j => ⟨(by norm_num : (0:ℝ) ≤ 0.09).trans
          (region_coord_bounds hg ht j).1,(region_coord_bounds hg ht j).2⟩
        have h := mem_boxIndex_rect hp hcube
        refine le_trans ?_ (single_le_sum (f:=fun i => F i t) (fun i _ => hnneg t i)
          (boxIndex_mem hp hcube))
        rw [Set.indicator_of_mem ht]; dsimp only [F]; rw [Set.indicator_of_mem h]
        exact covers hn hg ht h
      · rw [Set.indicator_of_notMem ht]
        exact sum_nonneg (fun i _ => hnneg t i)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hf i),← packed_spec hp hu,Nat.cast_sum,
        Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨hm,_,hv⟩ := OC.Grid.rect_measure hp i
      dsimp only [F]; rw [integral_indicator hm,setIntegral_const,hv,smul_eq_mul]
      have he (j : Fin d) : right n i j - left n i j = 1/(n:ℝ) := by
        unfold right left; ring
      simp only [he,prod_const,card_univ,Fintype.card_fin,height,one_div,inv_pow]
      have hn' : (n:ℝ) ≠ 0 := by positivity
      field_simp


end Wedge717.Pack.Dense
end
