import Conjectures.Goldbach.PcSphericalMeanSquare.LowSlices

namespace SphMS.SpherePC
noncomputable section
open Finset Real Filter UniformPC PCSphere PCDist

variable {h b : ℕ} {t : Fin h → Finset ℕ} {N e : ℤ} {Y : Plan (Fin h) → Plan (Fin h)}

theorem absorb (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, B ≤ exp (ε*h) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B/ε)
  filter_upwards [eventually_ge_atTop n] with h hh
  have h1 := (div_lt_iff₀ he).mp (hn.trans_le (Nat.cast_le.mpr hh))
  linarith [add_one_le_exp (ε*h)]

theorem tiny_weight (hb : 100 ≤ b) :
    ∀ᶠ h : ℕ in atTop, ∀ x y, 16 * (1/2:ℝ)^(h/250) * (|M0 b h x| * |M0 b h y|) ≤ 1 := by
  let ε := log 2/1000
  have hp : 0 < log 2 := log_pos (by norm_num)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨B,hB,hw⟩ := endpoint_exp_bound b hb he
  filter_upwards [absorb (16*B^2) he,eventually_ge_atTop (1000:ℕ)] with h h1 hh
  intro x y
  have hx (u) := hw h u (by omega) (M0 b h) (Or.inr (Or.inl rfl))
  have hb' : 0 < B := zero_lt_one.trans_le hB
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (hx x) (hx y) (abs_nonneg _)
    (by positivity)) (by positivity : 0 ≤ 16 * (1/2:ℝ)^(h/250))).trans ?_
  have heq : (1/2:ℝ)^(h/250) = exp (-(log 2)*(↑(h/250:ℕ):ℝ)) := by
    rw [mul_comm,exp_nat_mul,exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]
  rw [heq]
  calc
    _ = 16*B^2 * exp (-(log 2)*(↑(h/250:ℕ):ℝ)) * (exp (ε*h)*exp (ε*h)) := by ring
    _ ≤ exp (ε*h) * exp (-(log 2)*(↑(h/250:ℕ):ℝ)) * (exp (ε*h)*exp (ε*h)) := by gcongr
    _ ≤ _ := by
      rw [← exp_add,← exp_add,← exp_add,exp_le_one_iff]
      have hk : 3*(h:ℝ) ≤ 1000*↑(h/250:ℕ) := by
        exact_mod_cast (show 3*h ≤ 1000*(h/250) by omega)
      unfold ε
      linarith only [mul_le_mul_of_nonneg_left hk hp.le]

def cutBit (b h q : ℕ) : ℝ :=
  if Z_cut b h ≤ q * Y_cut b h ∧ q * Y_cut b h < b^h then 1 else 0

theorem cut_bound (b h q) : |cutBit b h q| ≤ 1 := by
  unfold cutBit; split <;> norm_num

theorem fixed_m0 (hb : 100 ≤ b) (hh : 1000 ≤ h) {q x}
    (hx : ∃ u < Y_cut b h, x = q * Y_cut b h + u) :
    M0 b h x = cutBit b h q * LambdaQR (Q_cut (b^h)) x := by
  obtain ⟨u,hu,rfl⟩ := hx
  unfold M0 cutBit
  simp only [coset_mem_Z_iff hb hh hu]
  split <;> simp

theorem fixed_weights (hb : 100 ≤ b) (hh : 1000 ≤ h) (p) {q x}
    (hx : ∃ u < Y_cut b h, x = q * Y_cut b h + u) :
    |weights b h p x - weights b h p (q*Y_cut b h)| ≤ 4*(1/2:ℝ)^(h/250) := by
  obtain ⟨u,hu,rfl⟩ := hx
  cases p
  · simp only [weights,Bool.false_eq_true,ite_false,sub_self,abs_zero]; positivity
  · change |omega_wt b h _ - omega_wt b h _| ≤ _
    by_cases hc : Z_cut b h ≤ q * Y_cut b h ∧ q * Y_cut b h < b^h
    · exact omega_wt_cell_diff_le hb hh hu hc.1 hc.2
    · simp only [omega_wt,coset_mem_Z_iff hb hh hu,ite_eq_right hc,sub_self,abs_zero]
      positivity

theorem model_diff (hb : 100 ≤ b) (hh : 1000 ≤ h)
    (ht : ∀ x y, 16 * (1/2:ℝ)^(h/250) * (|M0 b h x| * |M0 b h y|) ≤ 1)
    (p) {q r x y} (hx : ∃ u < Y_cut b h, x = q * Y_cut b h + u)
    (hy : ∃ u < Y_cut b h, y = r * Y_cut b h + u) :
    |modelF b h p x * modelF b h p y - (weights b h p (q*Y_cut b h) * weights b h p (r*Y_cut b h)) *
      (M0 b h x * M0 b h y)| ≤ 1 := by
  let w := weights b h p
  let X := q*Y_cut b h
  let Y := r*Y_cut b h
  have hw (u) : |w u| ≤ 2 := by
    obtain ⟨h1,h2⟩ := weights_bound hb (by omega : 2 ≤ h) p u
    exact (abs_of_nonneg h1).trans_le h2
  have hd : |w x*w y - w X*w Y| ≤ 16*(1/2:ℝ)^(h/250) := by
    rw [show w x*w y - w X*w Y = (w x-w X)*w y + w X*(w y-w Y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (fixed_weights hb hh p hx) (hw y) (abs_nonneg _)
      (by positivity)) (mul_le_mul (hw X) (fixed_weights hb hh p hy) (abs_nonneg _)
      (by norm_num))).trans_eq (by ring)
  have he : modelF b h p x * modelF b h p y - (w X*w Y)*(M0 b h x*M0 b h y) =
      (w x*w y - w X*w Y)*(M0 b h x*M0 b h y) := by unfold modelF w; ring
  change |modelF b h p x * modelF b h p y - (w X*w Y)*(M0 b h x*M0 b h y)| ≤ _
  rw [he,abs_mul,abs_mul (M0 b h x)]
  exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans (ht x y)

theorem raw_model (hb : 100 ≤ b) (hh : 1000 ≤ h) (ht : LowCorr b h)
    (hf : Frame b t N e Y) {x} (hx : x ∈ grid t) :
    |mean (grid (lowT t)) (fun u =>
      M0 b h (value b (liftD x u)) * M0 b h (value b (Y (liftD x u))))| ≤ lowPrice b h N := by
  let f := fun (y : Plan (Fin h)) => LambdaQR (Q_cut (b^h)) (value b y)
  let c := cutBit b h (valD b (highD x)) * cutBit b h (valD b (highD (Y x)))
  have hc : |c| ≤ 1 := by
    unfold c
    rw [abs_mul]
    exact (mul_le_mul (cut_bound ..) (cut_bound ..) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have he (u) (hu : u ∈ grid (lowT t)) :
      M0 b h (value b (liftD x u)) * M0 b h (value b (Y (liftD x u))) =
        c * (f (liftD x u) * f (Y (liftD x u))) := by
    obtain ⟨h1,h2⟩ := hf.blocks hx hu
    rw [fixed_m0 hb hh h1,fixed_m0 hb hh h2]
    unfold c f; ring
  rw [mean_eq he,mean_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (ht t N e Y hf x hx)

theorem model_est (hb : 100 ≤ b) :
    ∀ᶠ h : ℕ in atTop, ∀ p, Estimate b h (cellCost (Pc4.inflation b)) (modelF b h p) := by
  filter_upwards [low_corr hb,tiny_weight hb,log_late hb,eventually_ge_atTop (1000:ℕ)]
    with h hc ht hl hh
  intro p t N e Y hf
  refine partition_abs hf.cell.ne highD ?_
  intro x hx
  rw [mean_low hx]
  let c := weights b h p (valD b (highD x)*Y_cut b h) *
    weights b h p (valD b (highD (Y x))*Y_cut b h)
  let f := fun u => modelF b h p (value b (liftD x u)) * modelF b h p (value b (Y (liftD x u)))
  let g := fun u => M0 b h (value b (liftD x u)) * M0 b h (value b (Y (liftD x u)))
  let s := grid (lowT t)
  have hs : s.Nonempty := grid_ne fun i => (hf.cell (atLow i)).2.1
  have hw (v) : |weights b h p v| ≤ 2 := by
    obtain ⟨h1,h2⟩ := weights_bound hb (by omega : 2 ≤ h) p v
    exact (abs_of_nonneg h1).trans_le h2
  have hc' : |c| ≤ 4 := by
    unfold c; rw [abs_mul]
    exact (mul_le_mul (hw _) (hw _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hd : |mean s f - c * mean s g| ≤ 1 := by
    rw [← mean_mul,← mean_sub]
    exact mean_abs_le hs fun u hu => model_diff hb hh ht p (hf.blocks hx hu).1 (hf.blocks hx hu).2
  have hu : |mean s f| ≤ 1 + 4*lowPrice b h N := by
    have htri := abs_add_le (mean s f - c * mean s g) (c*mean s g)
    rw [sub_add_cancel] at htri
    refine htri.trans (add_le_add hd ?_)
    rw [abs_mul]
    exact mul_le_mul hc' (raw_model hb hh hc hf hx) (abs_nonneg _) (by norm_num)
  have hr : ((rad_divs b).card:ℝ) ≤ Pc4.inflation b := by
    apply Nat.cast_le.mpr
    unfold Pc4.inflation
    split
    · next hp => exact rad_divs_prime hp
    · exact (rad_divs_card_le (by omega : 1 ≤ b)).trans (Nat.le_succ b)
  have hs' := mag_one (by omega : 1 ≤ h) N
  have h0 := mag_nn h N
  have he : lowPrice b h N ≤ (Pc4.inflation b:ℝ)^2 * (63 * mag h N) := by
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) hr _) _ _ (by positivity)
    · unfold mag
      split
      · exact mul_le_mul_of_nonneg_left hl.2 (by norm_num)
      · exact mul_le_mul_of_nonneg_right (by norm_num) (ss_nn _)
    · have hL : 0 ≤ PCFourier.logs (b^h) := by
        unfold PCFourier.logs
        exact mul_nonneg (by norm_num) (log_nonneg (Nat.one_le_cast.mpr
          (pow_pos (show 0 < b by omega) _)))
      have := ss_nn N
      split <;> positivity
  refine hu.trans ?_
  unfold cellCost
  linarith only [hs',he,mul_nonneg (Pc4.pc_pos (Pc4.inflation b)).le h0]

end
end SphMS.SpherePC
