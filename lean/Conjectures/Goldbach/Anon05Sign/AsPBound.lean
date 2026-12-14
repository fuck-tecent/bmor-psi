import Conjectures.Goldbach.Anon05Sign.AsPVal
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT

open GaussianChen GaussDisk Finset Real Filter Topology
open scoped Classical
noncomputable section
namespace As05

theorem H_lt_one (F : Fn) {T : ℝ} (ht : T < 1) : H F T = 0 := by
  apply sum_eq_zero
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hz
  exact (not_lt_of_ge ((N_ge h₁).trans (mem_disk.mp h₂)) ht).elim

theorem H_strip {p : G} (hp : IsPrimaryPrime p) (F : Fn)
    {S : Finset G} (hs : ∀ q ∈ S, IsPrimaryPrime q) (hn : p ∉ S)
    {X B : ℝ} (hb : 0 ≤ B)
    (hh : ∀ T : ℝ, T ≤ X → ‖H (fac F (insert p S)) T‖ ≤ B) :
    ∀ T : ℝ, T ≤ X → ‖H (fac F S) T‖ ≤ B * exp (2*‖1-F p‖/N p) := by
  have hp2 : 2 ≤ N p := by rw [N_nat]; exact_mod_cast gnorm_prime_ge_two hp.2
  have hp' : 0 < N p := by linarith
  let D (T : ℝ) := H (fac F S) T - H (fac F (insert p S)) T
  let C := ‖1 - F p‖ * B
  have hc : 0 ≤ C := by unfold C; positivity
  have hrec (T : ℝ) (ht : T ≤ X) : ‖D T‖ ≤ 2 * C / N p := by
    induction hN : ⌊T⌋₊ using Nat.strong_induction_on generalizing T with
    | ind n ih =>
      by_cases ht' : T < 1
      · simp only [D,H_lt_one _ ht',sub_self,norm_zero]
        positivity
      have h1 := le_of_not_gt ht'
      have h2 := div_le_self (by linarith : 0 ≤ T) (by linarith : 1 ≤ N p)
      have h3 := h2.trans ht
      have hn' : ⌊T / N p⌋₊ < n := by
        have hfloor : 1 ≤ n := by rw [← hN]; exact Nat.le_floor (by simpa)
        have hfn : (1:ℝ) ≤ n := by exact_mod_cast hfloor
        have hlt := Nat.lt_floor_add_one T
        rw [hN] at hlt
        rw [Nat.floor_lt (by positivity),div_lt_iff₀ hp']
        nlinarith
      have hi := ih _ hn' _ h3 rfl
      have hid : D T = (D (T/N p) + (1-F p) * H (fac F (insert p S)) (T/N p)) /
          (N p:ℂ) := by
        unfold D
        rw [H_change hp F hs hn T]
        ring
      rw [hid,norm_div,Complex.norm_real,Real.norm_of_nonneg hp'.le]
      apply div_le_div_of_nonneg_right _ hp'.le
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have hle : 2 * C / N p ≤ C := (div_le_iff₀ hp').mpr (by nlinarith)
      exact (add_le_add (hi.trans hle)
        (mul_le_mul_of_nonneg_left (hh _ h3) (norm_nonneg _))).trans_eq
          (show C+C = 2*C by ring)
  intro T ht
  have hv := (norm_sub_norm_le (H (fac F S) T) (H (fac F (insert p S)) T)).trans (hrec T ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hb)
  dsimp only [C] at hv
  rw [show B * (2*‖1-F p‖/N p+1) = 2*(‖1-F p‖ * B)/N p + B by ring]
  linarith only [hv,hh T ht]

theorem H_strip_all (F : Fn) {S : Finset G} (hs : ∀ q ∈ S, IsPrimaryPrime q)
    {X B : ℝ} (hb : 0 ≤ B)
    (hh : ∀ T : ℝ, T ≤ X → ‖H (fac F S) T‖ ≤ B) :
    ∀ T : ℝ, T ≤ X →
      ‖H (fun _ => 1) T‖ ≤ B * exp (∑ p ∈ S, 2*‖1-F p‖/N p) := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    have he : fac F ∅ = fun _ => 1 := by ext; simp [fac]
    simpa [he] using hh
  | @insert p S hn ih =>
    have hp := hs p (mem_insert_self ..)
    have hs' (q : G) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    rw [sum_insert hn,exp_add,← mul_assoc]
    exact ih hs' (by positivity) (H_strip hp F hs' hn hb hh)

end As05

namespace As05

def disc (F : Fn) (T : ℝ) := ∑ z ∈ (disk T).erase 0, F z
def W (F : Fn) (n : ℕ) := H F n - disc F n / (↑(n+1:ℕ):ℂ)

theorem disc_count {T : ℝ} (ht : 1 ≤ T) (F : Fn) (hb : ∀ z, ‖F z‖ ≤ 1) :
    ‖disc F T‖ ≤ 47*T := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun z _ => hb z)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (disk_le ht)

theorem disc_min {T : ℝ} (ht : 1 ≤ T) :
    T/100 ≤ (disc (fun _ => 1) T).re := by
  have h0 : (0:G) ∈ disk T := mem_disk.mpr (by rw [N_zero]; linarith)
  rw [disc,sum_const,nsmul_eq_mul,mul_one,Complex.natCast_re]
  by_cases h : T ≤ 100
  · have h1 : (1:G) ∈ (disk T).erase 0 :=
      mem_erase.mpr ⟨one_ne_zero,mem_disk.mpr (by rw [N_one]; exact ht)⟩
    have h2 : ((1:ℕ):ℝ) ≤ ((disk T).erase 0).card := Nat.cast_le.mpr (show 1 ≤ ((disk T).erase 0).card from
      card_pos.mpr ⟨_,h1⟩)
    push_cast at h2
    linarith
  have h2 : 0 ≤ T := by linarith
  have hs := Real.sq_sqrt h2
  have hsq : 10*Real.sqrt T ≤ T := by nlinarith
  rw [card_erase_of_mem h0, Nat.cast_sub (show 1 ≤ (disk T).card from card_pos.mpr ⟨_,h0⟩)]
  push_cast
  nlinarith [(abs_le.mp (disk_count h2)).1,Real.pi_gt_three]

theorem W_zero (F : Fn) : W F 0 = 0 := by
  have h : ((disk 0).erase 0) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun z hz => (N_pos (mem_erase.mp hz).1).not_ge (mem_disk.mp (mem_erase.mp hz).2)
  simp [W,H,disc,h]

theorem W_succ (F : Fn) (n : ℕ) :
    W F (n+1) = W F n + disc F (n+1:ℕ) / (↑(n+1:ℕ):ℂ) / (↑(n+2:ℕ):ℂ) := by
  let D (n : ℕ) := (disk n).erase 0
  have hs : D n ⊆ D (n+1) := by
    apply erase_subset_erase
    intro z hz
    rw [mem_disk] at hz ⊢
    exact hz.trans (by exact_mod_cast n.le_succ)
  have hd : H F (n+1:ℕ) - H F n =
      (disc F (n+1:ℕ) - disc F n) / (↑(n+1:ℕ):ℂ) := by
    change (∑ z ∈ D (n+1), F z / (N z:ℂ)) - ∑ z ∈ D n, F z / (N z:ℂ) =
      ((∑ z ∈ D (n+1), F z) - ∑ z ∈ D n, F z) / _
    rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,sum_div]
    apply sum_congr rfl
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_sdiff.mp hz
    obtain ⟨hz₀,hz'⟩ := mem_erase.mp hz₁
    have hgt : ¬N z ≤ n := fun h => hz₂ (mem_erase.mpr ⟨hz₀,mem_disk.mpr h⟩)
    rw [mem_disk,N_nat] at hz'
    rw [N_nat,not_le] at hgt
    have he : gnorm z = n+1 := Nat.le_antisymm (Nat.cast_le.mp hz') (Nat.cast_lt.mp hgt)
    rw [N_nat,he,Complex.ofReal_natCast]
  unfold W
  rw [sub_eq_iff_eq_add.mp hd]
  have h₁ : (↑(n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₂ : (↑(n+2:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  push_cast
  ring

theorem log_steps (n : ℕ) :
    1 / ((n:ℝ)+2) ≤ log ((n:ℝ)+2) - log ((n:ℝ)+1) ∧
    log ((n:ℝ)+2) - log ((n:ℝ)+1) ≤ 2 / ((n:ℝ)+2) := by
  constructor
  · have h := log_le_sub_one_of_pos (by positivity : 0 < ((n:ℝ)+1)/((n:ℝ)+2))
    rw [log_div (by positivity) (by positivity)] at h
    rw [div_le_iff₀ (by positivity)]
    have hv := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)+2)
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at hv
    linarith
  · rw [← log_div (by positivity) (by positivity)]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith

theorem W_lower (n : ℕ) : log (n+1:ℕ)/200 ≤ (W (fun _ => 1) n).re := by
  induction n with
  | zero => simp [W_zero]
  | succ n ih =>
    rw [W_succ,Complex.add_re]
    have hs := disc_min (T:=(n+1:ℕ)) (by simp)
    have h :
        1 / (100*((n:ℝ)+2)) ≤
          (disc (fun _ => 1) (n+1:ℕ) / (↑(n+1:ℕ):ℂ) / (↑(n+2:ℕ):ℂ)).re := by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.div_ofReal_re]
      push_cast at hs ⊢
      rw [← div_div,div_le_div_iff_of_pos_right (by positivity),le_div_iff₀ (by positivity)]
      linarith
    have h' := add_le_add ih h
    refine le_trans ?_ h'
    push_cast
    rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    rw [mul_comm (100:ℝ),← div_div]
    have hi := (log_steps n).2
    rw [show 2/((n:ℝ)+2) = 2*(1/((n:ℝ)+2)) by ring] at hi
    linarith only [hi]

end As05

namespace As05

theorem W_upper (F : Fn) (hf : ∀ z, ‖F z‖ ≤ 1)
    {X Y D : ℝ} (hy : 1 ≤ Y) (hd : 0 ≤ D)
    (h : ∀ t : ℝ, Y ≤ t → t ≤ X → ‖disc F t‖ ≤ t * D)
    (n : ℕ) (hn : (n:ℝ) ≤ X) :
    ‖W F n‖ ≤ 47*log (min (n:ℝ) Y + 1) + D*log ((n:ℝ)+1) := by
  induction n with
  | zero =>
    rw [W_zero,norm_zero,Nat.cast_zero,min_eq_left (by linarith : 0 ≤ Y)]
    simp
  | succ n ih =>
    push_cast at hn ⊢
    have ih' := ih (by linarith)
    rw [W_succ]
    refine (norm_add_le _ _).trans ((add_le_add ih' le_rfl).trans ?_)
    rw [norm_div,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    push_cast
    have hstep := (log_steps n).1
    rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    by_cases hle : (n:ℝ)+1 ≤ Y
    · have h1 : 1 ≤ (n:ℝ)+1 := by simp
      rw [min_eq_left (by linarith : (n:ℝ) ≤ Y),min_eq_left hle,
        show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
      have hb := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (disc_count h1 F hf) (by positivity : 0 ≤ (n:ℝ)+1)) (by positivity : 0 ≤ (n:ℝ)+2)
      rw [mul_div_cancel_right₀ _ (by positivity)] at hb
      have hl := mul_le_mul_of_nonneg_left hstep (by norm_num : (0:ℝ) ≤ 47)
      have hmono := log_le_log (by positivity : 0 < (n:ℝ)+1) (by linarith : (n:ℝ)+1 ≤ (n:ℝ)+2)
      rw [← mul_div_assoc,mul_one] at hl
      linarith only [hb,hl,mul_le_mul_of_nonneg_left hmono hd]
    · have hb := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (h _ (le_of_not_ge hle) hn) (by positivity : 0 ≤ (n:ℝ)+1)) (by positivity : 0 ≤ (n:ℝ)+2)
      rw [mul_div_cancel_left₀ _ (by positivity)] at hb
      have hmono := log_le_log (show 0 < min (n:ℝ) Y + 1 by positivity)
        (add_le_add_left (min_le_min_right Y (by linarith : (n:ℝ) ≤ (n:ℝ)+1)) 1)
      have hl := mul_le_mul_of_nonneg_left hstep hd
      rw [← mul_div_assoc,mul_one] at hl
      linarith only [hb,hl,hmono]

end As05

namespace As05

theorem H_lower {X : ℝ} (hx : 1 ≤ X) :
    log X / 200 ≤ ‖H (fun _ => 1) (⌊X⌋₊:ℝ)‖ := by
  let n := ⌊X⌋₊
  have hn : 1 ≤ (n:ℝ) := by
    exact_mod_cast (show 1 ≤ n from Nat.le_floor (by simpa))
  have hl := W_lower n
  rw [W,Complex.sub_re,← Complex.ofReal_natCast,Complex.div_ofReal_re] at hl
  have hd := disc_min hn
  have h0 : 0 ≤ (disc (fun _ => 1) n).re / (↑(n+1:ℕ):ℝ) :=
    div_nonneg (by linarith) (by positivity)
  have hz := log_le_log (by linarith : 0 < X)
    (show X ≤ ((n+1:ℕ):ℝ) by dsimp [n]; push_cast; exact (Nat.lt_floor_add_one _).le)
  change log X / 200 ≤ ‖H (fun _ => 1) n‖
  linarith only [hl,h0,hz,Complex.re_le_norm (H (fun _ => 1) n)]

theorem H_upper (F : Fn) (hf : ∀ z, ‖F z‖ ≤ 1)
    {X M : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ log X) (hm : 1 ≤ M)
    (h : ∀ t : ℝ, exp M ≤ t → t ≤ X → ‖disc F t‖ ≤ t / (log X)^2)
    (T : ℝ) (ht : T ≤ X) : ‖H F T‖ ≤ 150*M := by
  by_cases h1 : T < 1
  · rw [H_lt_one _ h1,norm_zero]
    linarith
  let n := ⌊T⌋₊
  have hn : 1 ≤ (n:ℝ) := by
    exact_mod_cast (show 1 ≤ n from Nat.le_floor (by simpa using le_of_not_gt h1))
  have hm' : 1 ≤ exp M := one_le_exp (by linarith)
  have hn' : (n:ℝ) ≤ X := (Nat.floor_le (by linarith : 0 ≤ T)).trans ht
  have hw := W_upper (X:=X) F hf hm' (by positivity : 0 ≤ 1/(log X)^2)
    (fun t he hx' => by rw [← mul_div_assoc,mul_one]; exact h t he hx') n hn'
  have he : H F T = W F n + disc F n / (↑(n+1:ℕ):ℂ) := by
    rw [W,sub_add_cancel,H,H,disk_eq (by linarith),disk_eq (by positivity),Nat.floor_natCast]
  have hi : ‖disc F n / (↑(n+1:ℕ):ℂ)‖ ≤ 47 := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
    push_cast
    linarith [disc_count hn F hf]
  have hy : log (min (n:ℝ) (exp M) + 1) ≤ 2*M := by
    have hy := log_le_log (show 0 < min (n:ℝ) (exp M) + 1 by positivity)
      (show min (n:ℝ) (exp M) + 1 ≤ 2*exp M by linarith [min_le_right (n:ℝ) (exp M)])
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hy
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hz : 1/(log X)^2 * log ((n:ℝ)+1) ≤ 2 := by
    have hz := log_le_log (show 0 < (n:ℝ) + 1 by positivity)
      (show (n:ℝ)+1 ≤ 2*X by linarith)
    rw [log_mul (by norm_num) (by linarith)] at hz
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  linarith only [hi,hw,hy,hz,hm]

end As05

namespace As05

theorem p_mass : ∀ᶠ X : ℝ in atTop,
    (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 1/N p) ≤ 2 * log (log X) := by
  obtain ⟨C,_,hc⟩ := gMertens_sum_inv_error
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually
      (eventually_ge_atTop (log 4 + C / log 2))] with X hx hb
  change log 4 + C / log 2 ≤ log (log X) at hb
  let n := ⌊X⌋₊ + 1
  have hn : X < n := by dsimp [n]; push_cast; exact Nat.lt_floor_add_one _
  have h2 : 2 ≤ n := by exact_mod_cast (hx.trans hn.le)
  have h2' : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hnl : log (n:ℝ) ≤ 2 * log X := by
    have ht : (n:ℝ) ≤ X^2 := by
      dsimp [n]
      push_cast
      nlinarith [Nat.floor_le (show 0 ≤ X by linarith)]
    simpa [log_pow] using log_le_log (by linarith : 0 < (n:ℝ)) ht
  have ht := log_le_log (div_pos (log_pos (by linarith : 1 < (n:ℝ))) h2')
    (show log n / log 2 ≤ 4 * log X from (div_le_iff₀ h2').mpr
      (by nlinarith [Real.log_two_gt_d9,log_pos (by linarith : 1 < X)]))
  rw [log_mul (by norm_num) (log_pos (by linarith : 1 < X)).ne'] at ht
  have he : gPrimaryPrimes ⌊X⌋₊ = gPrimeAnnulus 2 n := by
    ext p
    exact ⟨fun h => mem_filter.mpr ⟨h,gnorm_prime_ge_two (mem_gPrimaryPrimes.mp h).1.2⟩,
      fun h => (mem_filter.mp h).1⟩
  rw [he]
  simp only [N_nat]
  have hi := (abs_le.mp (hc 2 n le_rfl h2)).2
  push_cast at hi
  linarith only [hi,ht,hb]

theorem p_cost (z : ℂ) (hz : ‖z‖ ≤ 1) {ε : ℝ} (he : 0 < ε) :
    2*‖1-z‖ ≤ ε/10 + (20/ε)*(1-z.re) := by
  have hn : ‖1-z‖^2 ≤ 2*(1-z.re) := by
    have ht := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at ht ⊢
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im]
    linarith
  field_simp
  nlinarith [sq_nonneg (ε-10*‖1-z‖)]

theorem p_saving {X ε : ℝ} (he : 0 < ε) (hx : 1 ≤ log X)
    (F : Fn) (hf : ∀ z, ‖F z‖ ≤ 1)
    (ht : (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 1/N p) ≤ 2 * log (log X))
    (hd : (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, (1-(F p).re)/N p) ≤
      (ε/100)^2 * log (log X)) :
    exp (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 2*‖1-F p‖/N p) ≤ (log X) ^ (ε/2) := by
  rw [Real.rpow_def_of_pos (show 0 < log X by linarith)]
  apply exp_le_exp.mpr
  calc
    _ ≤ (ε/10) * (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 1/N p) +
        (20/ε) * (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, (1-(F p).re)/N p) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      rw [← mul_div_assoc,← mul_div_assoc,mul_one,← add_div]
      exact div_le_div_of_nonneg_right (p_cost _ (hf p) he) (N_nn p)
    _ ≤ (ε/10)*(2*log (log X)) + (20/ε)*((ε/100)^2 * log (log X)) := add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
        (mul_le_mul_of_nonneg_left hd (by positivity))
    _ ≤ _ := by
      field_simp
      nlinarith [log_nonneg hx]

end As05
