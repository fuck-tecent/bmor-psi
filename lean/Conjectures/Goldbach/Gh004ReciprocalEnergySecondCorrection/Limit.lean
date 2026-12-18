import Conjectures.Goldbach.Gh004ReciprocalEnergySecondCorrection.Trial
open Finset Filter Topology
namespace GHE
noncomputable section

def W (n : ℕ) (w : ℕ → ℝ) :=
  (n:ℝ) * ∑ i ∈ range n, ∑ j ∈ range n, K i j*w i*w j
def L (n : ℕ) := W n (fun _ => 1/(n:ℝ))
def values (n : ℕ) := {a : ℝ | ∃ w : ℕ → ℝ, (∀ i < n, 0 ≤ w i) ∧
    (∑ i ∈ range n, w i) = 1 ∧ a = W n w}
def E (n : ℕ) := sInf (values n)

lemma WQ {n : ℕ} (hn : 0 < n) (w : ℕ → ℝ) :
    W n w = Q n (fun i => (n:ℝ)*w i) := by
  have h : (∑ i ∈ range n, ∑ j ∈ range n, K i j*w i*w j) =
      ∑ i ∈ range n, w i * A n w i := by
    apply sum_congr rfl
    intro i _
    rw [A,mul_sum]
    apply sum_congr rfl
    intros; ring
  rw [W,h,Qscale,Q,av]
  field_simp

lemma LQ {n : ℕ} (hn : 0 < n) : L n = Q n one := by
  rw [L,WQ hn]
  congr 1
  funext
  unfold one
  field_simp
lemma Lform {n : ℕ} (hn : 0 < n) : L n = c n + 2*av n u := by
  rw [LQ hn,Q]
  calc
    _ = av n (fun i => c n-b n i + e n i) :=
      ac fun i hi => by rw [row hi,show one i = 1 from rfl,one_mul]
    _ = _ := by rw [aa,asub,aconst hn,bmean hn,em,sub_zero]

lemma value_below {n : ℕ} (hn : 0 < n) (hh : 3 ≤ H n) {x : ℝ} (h : x ∈ values n) :
    Q n (trial n) - budget n ≤ c n^2*x := by
  obtain ⟨w,_,hs,rfl⟩ := h
  rw [WQ hn,← Qscale]
  apply opt hn hh
  rw [ak,ak,av,hs]
  field_simp

lemma value_trial {n : ℕ} (hn : 0 < n) (hh : 3 ≤ H n) :
    Q n (trial n) / c n ^ 2 ∈ values n := by
  have hc := cp hh
  let w := fun i => trial n i / (c n*n)
  have hs : ∑ i ∈ range n, trial n i = c n*n :=
    (div_eq_iff (by positivity : (n:ℝ) ≠ 0)).mp (trmean hn)
  refine ⟨w,fun i hi => div_nonneg (trpos hi hh) (by positivity),?_,?_⟩
  · unfold w
    rw [← sum_div,hs]
    field_simp
  · rw [WQ hn,div_eq_iff (by positivity),mul_comm,← Qscale]
    congr 1
    funext i
    unfold w
    field_simp

lemma Emin {n : ℕ} (hn : 0 < n) (hh : 3 ≤ H n) :
    Q n (trial n) - budget n ≤ c n^2*E n ∧ c n^2*E n ≤ Q n (trial n) := by
  have hc := cp hh
  have ht := value_trial hn hh
  have h : ∀ x ∈ values n, (Q n (trial n) - budget n)/c n^2 ≤ x :=
    fun x hx => (div_le_iff₀' (by positivity)).mpr (value_below hn hh hx)
  exact ⟨(div_le_iff₀' (by positivity)).mp (le_csInf ⟨_,ht⟩ h),
    (le_div_iff₀' (by positivity)).mp (csInf_le ⟨_,h⟩ ht)⟩

def rem (n i : ℕ) := b n i * (rho n i + 2*c n*e n i)

lemma trialEq {n : ℕ} (hn : 0 < n) :
    c n ^ 2 * L n - Q n (trial n) - c n*V =
      c n*(av n (fun i => b n i ^ 2)-V) -
        av n (fun i => b n i * r n i) - av n (rem n) := by
  have h : Q n (b n) + 2*c n*av n (fun i => b n i * A n one i) =
      av n (fun i => 2*c n^2*b n i - c n*(b n i^2) + b n i*r n i + rem n i) := by
    rw [Q,← ak,← aa]
    apply ac
    intro i hi
    rw [row hi]
    unfold rem rho
    ring
  rw [aa,aa,asub,ak,ak,bmean hn] at h
  unfold trial
  rw [LQ hn,Qlin]
  linarith

lemma bbErr {n : ℕ} (hn : 0 < n) : |av n (fun i => b n i ^ 2)-V| ≤ 8*av n u := by
  have h : 0 ≤ z-av n B ∧ z-av n B ≤ 2*av n u := by
    rw [show z-av n B = av n (fun i => z-B i) by rw [asub,aconst hn],← ak]
    exact ⟨az fun i _ => (Btail i).1,am fun i _ => (Btail i).2⟩
  rw [bb n hn,Xtwo hn,V]
  change |4*(2-av n u)-2*av n B-4-(4-2*z)| ≤ _
  exact abs_le.mpr ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩

lemma remErr {n : ℕ} (hh : 3 ≤ H n) :
    |av n (rem n)| ≤ 56 * (H n ^ 2 * av n u) := by
  refine (aabs _ _).trans ?_
  calc
    _ ≤ av n (fun i => 28*H n^2 * e n i) := by
      apply am
      intro i hi
      have h : |rho n i + 2*c n*e n i| ≤ 14*H n*e n i := by
        apply (abs_add_le _ _).trans
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (cp hh).le) (ep n i))]
        unfold c
        linarith [rhobd hi (by linarith),ep n i]
      unfold rem
      rw [abs_mul]
      refine (mul_le_mul (bbd hi (by linarith)) h (abs_nonneg _) (by linarith)).trans_eq ?_
      ring
    _ = _ := by rw [ak,em]; ring

lemma budlim : Tendsto budget atTop (𝓝 0) := by
  unfold budget
  simpa [budget] using (ctop.const_div_atTop 4000000000000).add ((AH 2).const_mul 10000)

lemma mainlim :
    Tendsto (fun n => c n ^ 2 * (L n - E n) - c n * V) atTop (𝓝 (16-10*t)) := by
  have h1 : Tendsto (fun n => c n*(av n (fun i => b n i ^ 2)-V)) atTop (𝓝 0) := by
    apply vanish (show Tendsto (fun n => 16*(H n*av n u)) _ (𝓝 0) by simpa using (AH 1).const_mul 16)
    filter_upwards [eventually_gt_atTop 0,Htop.eventually (eventually_ge_atTop 3)] with n hn hh
    rw [abs_mul,abs_of_pos (cp hh)]
    apply (mul_le_mul_of_nonneg_left (bbErr hn) (cp hh).le).trans
    unfold c
    linarith [show 0 ≤ av n u from az fun i _ => (up i).le]
  have h2 : Tendsto (fun n => av n (rem n)) atTop (𝓝 0) := by
    apply vanish (show Tendsto (fun n => 56*(H n^2*av n u)) _ (𝓝 0) by simpa using (AH 2).const_mul 56)
    filter_upwards [Htop.eventually (eventually_ge_atTop 3)] with n hh using remErr hh
  have h3 : Tendsto (fun n => Q n (trial n)-c n^2*E n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ budlim
    · filter_upwards [eventually_gt_atTop 0,Htop.eventually (eventually_ge_atTop 3)] with n hn hh
      exact sub_nonneg.mpr (Emin hn hh).2
    · filter_upwards [eventually_gt_atTop 0,Htop.eventually (eventually_ge_atTop 3)] with n hn hh
      linarith only [(Emin hn hh).1]
  have h := ((h1.sub brlim).sub h2).add h3
  rw [show (0:ℝ)-(-16+10*t)-0+0=16-10*t by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  linarith only [trialEq hn]

lemma finalLim :
    Tendsto (fun n => L n ^ 2 * (L n-E n)-L n*V) atTop (𝓝 (16-10*t)) := by
  have h : Tendsto (fun n => L n-c n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => 2*av n u) atTop (𝓝 0) := by simpa using (AH 0).const_mul 2
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Lform hn]; ring
  have hr : Tendsto (fun n => L n/c n) atTop (𝓝 1) := by
    have ht := (h.div_atTop ctop).add_const 1
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [ctop.eventually (eventually_gt_atTop 0)] with n hn
    field_simp
    ring
  have ht := ((hr.pow 2).mul mainlim).add ((hr.mul h).mul_const V)
  rw [one_pow,one_mul,mul_zero,zero_mul,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [ctop.eventually (eventually_gt_atTop 0)] with n hn
  field_simp
  ring
