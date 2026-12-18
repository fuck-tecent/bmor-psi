import Mathlib
import Conjectures.TriangleLogSaving.Ix1
import Conjectures.TriangleLogSaving.Ix2

/- IX5. Use IX1 with half the exponent slack. On the good prime rows,
one short finite mesh of dilations recovers the whole periodic wave.
IX2 then transfers its approximate eigenrelations to any translation. -/
open Real Finset MeasureTheory Filter
namespace PeriodicSeparation
noncomputable section

def e (t : ℝ) := Complex.exp (Complex.I * (t:ℂ))
def θ (X : ℕ) (w : ℝ) (k : ℕ) := w * log ((k:ℝ)/X)
def err (X : ℕ) (w b s : ℝ) (a : ℕ → ℂ) (P : ℝ → ℂ) (k : ℕ) :=
  ‖a k - e (b+s*log k) * P (θ X w k)‖
def step (w t : ℝ) (m : ℕ) := ⌈(m:ℝ)*Real.exp (t/w)⌉₊
def R (X : ℕ) := Finset.Icc X (5*X/4)
def row (X j : ℕ) := Finset.Icc (X/j+1) ((11*X)/(10*j))
def mass (X p : ℕ) (E : ℕ → ℝ) := ∑ k ∈ R X, if p ∣ k then E k else 0

lemma e_add (u v : ℝ) : e (u+v) = e u * e v := by
  simp [e,mul_add,Complex.exp_add]

lemma e_norm (u : ℝ) : ‖e u‖ = 1 := Complex.norm_exp_I_mul_ofReal u

lemma rowRatio {X p q : ℕ} {a : ℕ → ℂ} (hX : 0 < X) (hp : 0 < p) (hq : 0 < q)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n)
    (w b s : ℝ) (P : ℝ → ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ m : ℕ, 0 < m →
      ‖P (θ X w (p*m) + w*log ((q:ℝ)/p)) - z*P (θ X w (p*m))‖ ≤
        err X w b s a P (p*m) + err X w b s a P (q*m) := by
  let u := a q / a p
  let d := s * log ((q:ℝ)/p)
  have hu : ‖u‖ = 1 := by unfold u; rw [norm_div,ha _ hq,ha _ hp,div_one]
  have hn : a p ≠ 0 := norm_ne_zero_iff.mp (by rw [ha p hp]; norm_num)
  refine ⟨u * e (-d), by rw [norm_mul,hu,e_norm,mul_one], ?_⟩
  intro m hm
  have hlog : log ((q*m:ℕ):ℝ) = log ((p*m:ℕ):ℝ) + log ((q:ℝ)/p) := by
    rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity)]
    ring
  have ht : θ X w (q*m) = θ X w (p*m) + w*log ((q:ℝ)/p) := by
    unfold θ
    rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity), hlog]
    ring
  let f := fun k : ℕ => e (b+s*log k)*P (θ X w k)
  have he : u*a (p*m) = a (q*m) := by
    rw [hmul _ _ hp hm, hmul _ _ hq hm, ← mul_assoc]
    unfold u
    rw [div_mul_cancel₀ _ hn]
  have hi : e (b+s*log (q*m:ℕ)) *
      (P (θ X w (p*m) + w*log ((q:ℝ)/p)) - u*e (-d)*P (θ X w (p*m))) =
        f (q*m)-u*f (p*m) := by
    unfold f
    rw [ht,mul_sub, ← mul_assoc, mul_left_comm _ u, ← e_add]
    rw [show b+s*log (q*m:ℕ)+ -d = b+s*log (p*m:ℕ) by unfold d; rw [hlog]; ring]
    ring
  have hh := congrArg (fun y : ℂ => ‖y‖) hi
  rw [norm_mul,e_norm,one_mul] at hh
  rw [hh]
  calc
    _ ≤ ‖f (q*m)-a (q*m)‖ + ‖a (q*m)-u*f (p*m)‖ := by
      simpa [dist_eq_norm] using dist_triangle (f (q*m)) (a (q*m)) (u*f (p*m))
    _ = _ := by
      rw [show a (q*m) - u*f (p*m) = u*(a (p*m)-f (p*m)) by rw [mul_sub,he],
          norm_mul,hu,one_mul,norm_sub_rev (f (q*m)),add_comm]
      rfl

lemma step_mono {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) : StrictMono (step w t) := by
  have h : 1 ≤ Real.exp (t/w) := Real.one_le_exp_iff.mpr (by positivity)
  intro i j hij
  apply Nat.lt_ceil.mpr
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ (i:ℝ)*Real.exp (t/w) by positivity)
  have h2 : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hij)
  unfold step
  nlinarith [mul_le_mul_of_nonneg_right h2 (Real.exp_pos (t/w)).le]



lemma row_size {X p : ℕ} (hp : 0 < p) (hh : 100*p ≤ X) :
    (X:ℝ) ≤ 20*p*((row X p).card:ℝ) := by
  have h1 := Nat.div_mul_le_self X p
  have h2 := Nat.lt_div_mul_add (a := 11*X) (show 0 < 10*p by positivity)
  have h3 : 11*X/(10*p) ≤ (row X p).card + X/p := by
    rw [row,Nat.card_Icc]; omega
  have h4 := Nat.mul_le_mul_right p h3
  have h : X ≤ 20*p*(row X p).card := by nlinarith
  exact_mod_cast h

lemma rangeFacts {X p q m : ℕ} {w t : ℝ} (hw : 1000 ≤ w)
    (hp : 0 < p) (hp' : p ≤ q) (hq : (q:ℝ) ≤ 21/20*p)
    (hs : (p:ℝ) ≤ √X) (hh : 100 ≤ √X)
    (ht : 0 ≤ t) (ht' : t ≤ 8) (hm : m ∈ row X p) :
    √X ≤ (m:ℝ) ∧ 0 < step w t m ∧ q*step w t m ∈ R X := by
  have hw' : 0 < w := by linarith
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
  have hlo : X < m*p := (Nat.div_lt_iff_lt_mul hp).mp h1
  have hup : m*(10*p) ≤ 11*X := (Nat.le_div_iff_mul_le (by positivity)).mp h2
  have hi : (X:ℝ) < (m:ℝ)*p := by exact_mod_cast hlo
  have htop : (m:ℝ)*(10*p) ≤ 11*X := by exact_mod_cast hup
  have hmw : √X ≤ (m:ℝ) := by
    by_contra! h
    have ht1 := mul_le_mul h.le hs (Nat.cast_nonneg _) (by positivity)
    rw [← sq,Real.sq_sqrt (by positivity)] at ht1
    linarith
  have ht1 : t/w ≤ 1/100 := (div_le_iff₀ hw').mpr (by linarith)
  have h : 1 ≤ Real.exp (t/w) := Real.one_le_exp_iff.mpr (by positivity)
  have he : Real.exp (t/w) ≤ 102/100 :=
    (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1-t/w)).mpr (by linarith))
  let r := step w t m
  have hmr : m ≤ r := by
    have hl : (m:ℝ) ≤ r :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) h).trans (Nat.le_ceil _)
    exact_mod_cast hl
  have hu : (r:ℝ) < (m:ℝ)*Real.exp (t/w) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hru : (r:ℝ) ≤ (103/100)*(m:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m)]
  have hprod := mul_le_mul hq hru (Nat.cast_nonneg _) (by positivity)
  have h5 : 4*(q*r) ≤ 5*X := by
    have h5' : 4*((q:ℝ)*r) ≤ 5*X := by linarith
    exact_mod_cast h5'
  have h6 := Nat.mul_le_mul hp' hmr
  rw [mul_comm m p] at hlo
  change _ ∧ 0 < r ∧ q*r ∈ R X
  have hm1 : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  exact ⟨hmw,hm1.trans_le hmr, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

lemma step_error {X j m : ℕ} {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t)
    (hm : 0 < (m:ℝ)) (hX : 0 < X) (hj : 0 < j) :
    |θ X w (j*step w t m) - (θ X w (j*m) + t)| ≤ w/m := by
  have hmp : (0:ℝ) < m := by linarith
  let a := (m:ℝ)*Real.exp (t/w)
  let r := step w t m
  have hma : (m:ℝ) ≤ a := le_mul_of_one_le_right hmp.le (Real.one_le_exp_iff.mpr (by positivity))
  have ha := lt_of_lt_of_le hmp hma
  have hr : a ≤ r := Nat.le_ceil _
  have hrp := lt_of_lt_of_le ha hr
  have hh : (r:ℝ) < a+1 := Nat.ceil_lt_add_one ha.le
  have he : θ X w (j*r) - (θ X w (j*m) + t) = w * log ((r:ℝ)/a) := by
    unfold θ a
    rw [Nat.cast_mul, Nat.cast_mul, log_div (by positivity) (by positivity),
        log_div (by positivity) (by positivity), log_div hrp.ne' (by positivity),
        log_mul (by positivity) hrp.ne', log_mul (by positivity) hmp.ne',
        log_mul hmp.ne' (by positivity), log_exp]
    field_simp
    ring
  change |θ X w (j*r) - _| ≤ _
  rw [he, abs_of_nonneg (mul_nonneg hw.le (Real.log_nonneg ((one_le_div ha).mpr hr)))]
  calc
    _ ≤ w * ((r:ℝ)/a - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hw.le
    _ ≤ w * (1/a) := by
      apply mul_le_mul_of_nonneg_left _ hw.le
      rw [sub_le_iff_le_add, div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
      linarith
    _ ≤ w/m := by
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left hw.le hmp hma


def grid (K i : ℕ) := (8:ℝ)*i/K

lemma grid_mem {K i : ℕ} (hK : 0 < K) (hi : i ∈ range (K+1)) :
    0 ≤ grid K i ∧ grid K i ≤ 8 := by
  unfold grid
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi) : (i:ℝ) ≤ K) (by norm_num)

lemma approx_grid {K : ℕ} (hK : 0 < K) (x : ℝ) :
    ∃ i ∈ range (K+1), ∃ n : ℤ, |x - n*(2*π) - grid K i| ≤ 8/(K:ℝ) := by
  let n := ⌊x/(2*π)⌋
  let t := x - n*(2*π)
  have h : 0 ≤ t := by
    have he := (le_div_iff₀ (by positivity : 0 < 2*π)).mp (Int.floor_le (x/(2*π)))
    exact sub_nonneg.mpr he
  have h' : t ≤ 8 := by
    have he := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp (Int.lt_floor_add_one (x/(2*π)))
    unfold t n
    linarith [pi_lt_four]
  let i := ⌊t*K/8⌋₊
  have hi : (i:ℝ) ≤ t*K/8 := Nat.floor_le (by positivity)
  have hi' : t*K/8 < (i:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨i,mem_range.mpr (Nat.lt_succ_of_le ?_),n,?_⟩
  · exact_mod_cast (show (i:ℝ) ≤ K by
      linarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) K)])
  · change |t - 8*i/(K:ℝ)| ≤ _
    rw [abs_le]
    constructor <;> field_simp <;> linarith

lemma sample {X p q K : ℕ} {w C ε : ℝ} (E : ℕ → ℝ) (he : ∀ k, 0 ≤ E k)
    (hw : 1000 ≤ w) (hK : 0 < K)
    (hp : 0 < p) (hp' : p ≤ q) (hq : (q:ℝ) ≤ 21/20*p)
    (hs : (p:ℝ) ≤ √X) (hh : 100 ≤ √X) (hx : 0 < (X:ℝ))
    (hpE : (p:ℝ)*mass X p E ≤ C) (hqE : (q:ℝ)*mass X q E ≤ C)
    (hC : 40*((K:ℝ)+1)*C < X*ε^2) :
    ∃ m ∈ row X p, ∀ i ∈ range (K+1),
      E (p*step w (grid K i) m) + E (q*step w (grid K i) m) < ε^2 := by
  let G := fun (r i m : ℕ) => E (r*step w (grid K i) m)
  have bound (r : ℕ) (hr : p ≤ r) (hr' : (r:ℝ) ≤ 21/20*p) (i : ℕ)
      (hi : i ∈ range (K+1)) : (∑ m ∈ row X p, G r i m) ≤ mass X r E := by
    obtain ⟨ht,ht'⟩ := grid_mem hK hi
    have inj : Function.Injective (fun m => r*step w (grid K i) m) := by
      intro m n h
      exact (step_mono (by linarith : 0 < w) ht).injective (Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) h)
    apply Finset.sum_le_sum_of_injOn _ inj.injOn
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      exact (rangeFacts hw hp hr hr' hs hh ht ht' hk).2.2
    · intro j _
      rw [ite_eq_left (dvd_mul_right r _)]
    · intro j _ _
      split <;> simp [he]
  let A := fun (m i : ℕ) => G p i m + G q i m
  have hm : 0 ≤ mass X q E := Finset.sum_nonneg fun k _ => by split <;> simp [he]
  have hb : (p:ℝ)*mass X q E ≤ C :=
    (mul_le_mul_of_nonneg_right (show (p:ℝ) ≤ q by exact_mod_cast hp') hm).trans hqE
  have hpx : 100*p ≤ X := by
    have h := mul_le_mul hh hs (Nat.cast_nonneg _) (by positivity)
    rw [← sq,sq_sqrt (by positivity)] at h
    exact_mod_cast h
  have hc : (∑ m ∈ row X p, ∑ i ∈ range (K+1), A m i) < ∑ _m ∈ row X p, ε^2 := by
    rw [sum_comm,sum_const,nsmul_eq_mul]
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (p:ℝ))).mp
    rw [Finset.mul_sum]
    have hl : (∑ i ∈ range (K+1), (p:ℝ)*∑ m ∈ row X p, A m i) ≤ ∑ _i ∈ range (K+1), 2*C := by
      apply Finset.sum_le_sum
      intro i hi
      unfold A
      rw [sum_add_distrib,mul_add,two_mul]
      exact add_le_add
        ((mul_le_mul_of_nonneg_left (bound p le_rfl (by linarith) i hi) (Nat.cast_nonneg _)).trans hpE)
        ((mul_le_mul_of_nonneg_left (bound q hp' hq i hi) (Nat.cast_nonneg _)).trans hb)
    rw [sum_const,nsmul_eq_mul,card_range] at hl
    push_cast at hl
    linarith [mul_le_mul_of_nonneg_right (row_size hp hpx) (sq_nonneg ε)]
  obtain ⟨m,hm,h⟩ := Finset.exists_lt_of_sum_lt hc
  refine ⟨m,hm,fun i hi => ?_⟩
  exact (Finset.single_le_sum (f := A m) (fun j _ => add_nonneg (he _) (he _)) hi).trans_lt h


def Approx (P : ℝ → ℂ) (h ε : ℝ) :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, ‖P (x+h)-z*P x‖ ≤ ε

lemma tri {x y z : ℂ} : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa [dist_eq_norm] using dist_triangle x y z

lemma Approx.add {P : ℝ → ℂ} {h g ε η : ℝ} (hs : Approx P h ε)
    (ht : Approx P g η) : Approx P (h+g) (ε+η) := by
  obtain ⟨u,hu,hs⟩ := hs
  obtain ⟨v,hv,ht⟩ := ht
  refine ⟨u*v,by rw [norm_mul,hu,hv,mul_one],fun x => ?_⟩
  rw [add_comm h g,← add_assoc, mul_assoc u v]
  apply (tri (y := u*P (x+g))).trans
  rw [← mul_sub,norm_mul,hu,one_mul]
  exact add_le_add (hs _) (ht _)

lemma Approx.neg {P : ℝ → ℂ} {h ε : ℝ} (hs : Approx P h ε) : Approx P (-h) ε := by
  obtain ⟨u,hu,hs⟩ := hs
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  refine ⟨u⁻¹,by rw [norm_inv,hu,inv_one],fun x => ?_⟩
  have ht := hs (x + -h)
  rw [neg_add_cancel_right,norm_sub_rev] at ht
  have he : P (x + -h) - u⁻¹*P x = u⁻¹*(u*P (x + -h)-P x) := by
    rw [mul_sub,inv_mul_cancel_left₀ hn]
  rw [he,norm_mul,norm_inv,hu,inv_one,one_mul]
  exact ht

lemma combine {P : ℝ → ℂ} {w ε : ℝ} {S : Set ℝ} {N : ℕ}
    (hs : ∀ h ∈ S, Approx P (w*h) ε) (u v : ℕ → ℝ)
    (huv : ∀ j < N, u j ∈ S ∧ v j ∈ S) :
    Approx P (w*∑ j ∈ range N, (u j-v j)) (N*(ε+ε)) := by
  induction N with
  | zero =>
    refine ⟨1,norm_one,fun x => ?_⟩
    simp
  | succ n ih =>
    have ha := ih (fun j hj => huv j (by omega))
    have hb := (hs _ (huv n (by omega)).1).add (hs _ (huv n (by omega)).2).neg
    rw [sum_range_succ,mul_add,mul_sub,sub_eq_add_neg,Nat.cast_succ,add_mul,one_mul]
    exact ha.add hb

lemma impossible {P : ℝ → ℂ} {B τ η E : ℝ} (hB : 1 ≤ B)
    (hl : ∀ x y, ‖P x-P y‖ ≤ B*|x-y|)
    (hbad : ∀ z : ℂ, ‖z‖ = 1 → η ≤ ∫ t in Set.Icc 0 (2*π), ‖P (t+τ)-z*P t‖^2)
    (h : Approx P τ E) (hη : 8*E^2 < η) : False := by
  obtain ⟨z,hz,hh⟩ := h
  have hc : Continuous P := by
    apply LipschitzWith.continuous (K := ⟨B,by linarith⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,Real.dist_eq]
    exact hl x y
  have hi := hbad z hz
  have hp : 0 ≤ 2*π := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp] at hi
  have hu : (∫ t in (0:ℝ)..2*π, ‖P (t+τ)-z*P t‖^2) ≤ ∫ _t in (0:ℝ)..2*π, E^2 := by
    apply intervalIntegral.integral_mono_on hp (by apply Continuous.intervalIntegrable; fun_prop)
      (continuous_const.intervalIntegrable _ _)
    exact fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hh t) 2
  rw [intervalIntegral.integral_const,smul_eq_mul] at hu
  linarith [mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg E)]

lemma oneShift {X p q K : ℕ} {w b s B h ε C : ℝ} {a : ℕ → ℂ} {P : ℝ → ℂ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1)
    (hmul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n)
    (hpP : Function.Periodic P (2*π)) (hl : ∀ x y, ‖P x-P y‖ ≤ B*|x-y|)
    (hw : 1000 ≤ w) (hK : 0 < K) (hε : 0 < ε) (hB : 1 ≤ B)
    (hp : 0 < p) (hp' : p ≤ q) (hq : (q:ℝ) ≤ 21/20*p)
    (hs : (p:ℝ) ≤ √X) (hh : 100 ≤ √X) (hx : 0 < (X:ℝ))
    (hpE : (p:ℝ)*mass X p (fun k => err X w b s a P k ^ 2) ≤ C)
    (hqE : (q:ℝ)*mass X q (fun k => err X w b s a P k ^ 2) ≤ C)
    (hC : 40*((K:ℝ)+1)*C < X*ε^2)
    (h1 : B*(8/(K:ℝ)) ≤ ε) (h2 : B*(w/√X) ≤ ε) (h3 : B*(w*|h-log ((q:ℝ)/p)|) ≤ ε) :
    Approx P (w*h) (7*ε) := by
  have hxp : 0 < X := by exact_mod_cast hx
  have hw' : 0 < w := by linarith
  have hB' : 0 ≤ B := by linarith
  obtain ⟨z,hz,hz'⟩ := rowRatio hxp hp (hp.trans_le hp') ha hmul w b s P
  obtain ⟨m,hm,hm'⟩ := sample _ (fun _ => sq_nonneg _) hw hK hp hp' hq hs hh hx hpE hqE hC
  refine ⟨z,hz,fun x => ?_⟩
  obtain ⟨i,hi,n,hn⟩ := approx_grid hK (x - θ X w (p*m))
  obtain ⟨ht,ht'⟩ := grid_mem hK hi
  obtain ⟨hm1,hm2,_⟩ := rangeFacts hw hp hp' hq hs hh ht ht' hm
  let r := step w (grid K i) m
  let y := θ X w (p*r)
  let x' := x - n*(2*π)
  let L := log ((q:ℝ)/p)
  have hcost := hm' i hi
  have hsmall : ‖P (y+w*L) - z*P y‖ ≤ 2*ε := by
    apply (hz' _ hm2).trans
    nlinarith [sq_nonneg (err X w b s a P (p*r)-err X w b s a P (q*r))]
  have hclose : B*|x'-y| ≤ 2*ε := by
    let v := θ X w (p*m)+grid K i
    have hx' : |x'-v| ≤ 8/(K:ℝ) := by
      rw [show x'-v = x-θ X w (p*m)-n*(2*π)-grid K i by unfold x' v; ring]
      exact hn
    have hy : |v-y| ≤ w/√X := by
      rw [abs_sub_comm]
      exact (step_error hw' ht (by linarith : (0:ℝ) < m) hxp hp).trans
        (div_le_div_of_nonneg_left hw'.le (by linarith) hm1)
    apply (mul_le_mul_of_nonneg_left ((abs_sub_le _ v _).trans (add_le_add hx' hy)) hB').trans
    rw [mul_add]; linarith
  have hl1 : ‖P (x'+w*h)-P (y+w*L)‖ ≤ 3*ε := by
    apply (hl _ _).trans
    rw [show x'+w*h-(y+w*L) = (x'-y)+w*(h-L) by ring]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hB').trans
    rw [abs_mul,abs_of_pos hw',mul_add]
    unfold L
    linarith
  have hl2 : ‖z*P y-z*P x'‖ ≤ 2*ε := by
    rw [norm_sub_rev,← mul_sub,norm_mul,hz,one_mul]
    exact (hl x' y).trans hclose
  have hper (d : ℝ) : P (x'+d) = P (x+d) := by
    rw [show x'+d = x+d-n*(2*π) by unfold x'; ring]
    exact (hpP.int_mul n).sub_eq _
  rw [← hper,← (hpP.int_mul n).sub_eq x]
  exact (tri.trans (add_le_add hl1 (tri.trans (add_le_add hsmall hl2)))).trans (by linarith)


lemma ratio_bounds {h : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hh : h ∈ Set.Icc (1/100:ℝ) (1/50)) (he : |h-log ((q:ℝ)/p)| ≤ 1/100) :
    p ≤ q ∧ (q:ℝ) ≤ 21/20*p := by
  have hr : 0 < (q:ℝ)/p := by positivity
  obtain ⟨hl,hu⟩ := hh
  obtain ⟨h1,h2⟩ := abs_le.mp he
  have hb : 0 ≤ log ((q:ℝ)/p) := by linarith
  have ht : log ((q:ℝ)/p) ≤ 3/100 := by linarith
  have hl' := Real.one_le_exp_iff.mpr hb
  have ht' : Real.exp (log ((q:ℝ)/p)) ≤ 21/20 :=
    (Real.exp_bound_div_one_sub_of_interval hb (by linarith)).trans
      ((div_le_iff₀ (by linarith : 0 < 1-log ((q:ℝ)/p))).mpr (by linarith))
  rw [exp_log hr] at hl' ht'
  exact ⟨by exact_mod_cast (one_le_div (by positivity : (0:ℝ) < p)).mp hl',
    (div_le_iff₀ (by positivity : (0:ℝ) < p)).mp ht'⟩

lemma scales {δ B ε : ℝ} (hd : 0 < δ) (hd' : δ < 1/4) (hB : 1 ≤ B) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 100 ≤ √X ∧ (X:ℝ)^(-(1/2:ℝ)+δ/2) ≤ 1/100 ∧
      ∀ w : ℝ, w ≤ (X:ℝ)^(1/2-δ) →
      B*(w/√X) ≤ ε ∧ B*(w*(X:ℝ)^(-(1/2:ℝ)+δ/2)) ≤ ε := by
  have hBp : 0 < B := by linarith
  have lim : Tendsto (fun X : ℕ => (X:ℝ)^(-(δ/2))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < δ/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (10000:ℕ),
    lim.eventually (gt_mem_nhds (by positivity : 0 < min (1/100:ℝ) (ε/B)))] with X hX hx
  have hxp : (10000:ℝ) ≤ X := by exact_mod_cast hX
  have hp : (0:ℝ) < X := by linarith
  have h1 : (1:ℝ) ≤ X := by linarith
  obtain ⟨h2,h3⟩ := lt_min_iff.mp hx
  have he' : B*(X:ℝ)^(-(δ/2)) ≤ ε := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hBp).mp h3).le
  refine ⟨?_,?_,fun w hw => ⟨?_,?_⟩⟩
  · nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg (X:ℝ)]
  · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : -(1/2:ℝ)+δ/2 ≤ -(δ/2))).trans h2.le
  · apply le_trans _ he'
    apply mul_le_mul_of_nonneg_left _ hBp.le
    rw [div_le_iff₀ (by positivity : 0 < √(X:ℝ)),sqrt_eq_rpow,← rpow_add hp]
    exact hw.trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  · apply le_trans _ he'
    apply mul_le_mul_of_nonneg_left _ hBp.le
    apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (X:ℝ)^(-(1/2:ℝ)+δ/2))).trans
    rw [← rpow_add hp, show (1/2:ℝ)-δ+(-(1/2)+δ/2) = -(δ/2) by ring]

end
end PeriodicSeparation

open PeriodicSeparation in
theorem Conjectures.TriangleLogSaving.Ix5 :
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
∀ δ : ℝ, 0 < δ → δ < 1/4 →
∀ η B : ℝ, 0 < η → 1 ≤ B →
∃ c : ℝ, 0 < c ∧
∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∀ ω : ℝ, 1000 ≤ ω → ω ≤ (X:ℝ)^(1/2-δ) →
∀ P : ℝ → ℂ, (∀ t, ‖P t‖ = 1) → Function.Periodic P (2*Real.pi) →
 (∀ x y : ℝ, ‖P x-P y‖ ≤ B*|x-y|) →
 (∃ τ ∈ Set.Icc 0 (2*Real.pi), ∀ z : ℂ, ‖z‖ = 1 →
   η ≤ ∫ t in Set.Icc 0 (2*Real.pi), ‖P (t+τ)-z*P t‖^2) →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
∀ b σ : ℝ, c*X ≤ ∑ k ∈ R X,
 ‖a k - e (b+σ*Real.log k)*P (ω*Real.log ((k:ℝ)/X))‖^2 := by
  intro _e _R δ hd hd' η B hη hB
  have hBp : 0 < B := by linarith
  obtain ⟨C,γ,hC,hγ,X₁,hX₁,hpair⟩ :=
    Conjectures.TriangleLogSaving.Ix1 (δ/2) (by positivity) (by linarith)
  obtain ⟨N,hN,hwalk⟩ := Conjectures.TriangleLogSaving.Ix2 γ hγ
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  let ε := √η / (100*(N:ℝ))
  have he : 0 < ε := by unfold ε; positivity
  have hsmall : 8*((N:ℝ)*(7*ε+7*ε))^2 < η := by
    rw [show (N:ℝ)*(7*ε+7*ε) = (14/100)*√η by unfold ε; field_simp; ring,
      mul_pow,Real.sq_sqrt hη.le]
    linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (8*B/ε)
  have hK' : (0:ℝ) < K := lt_trans (by positivity) hK
  have hg : B*(8/(K:ℝ)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ hK']
    linarith [(div_lt_iff₀ he).mp hK]
  obtain ⟨X₂,hX₂⟩ := eventually_atTop.mp (scales hd hd' hB he)
  let c := ε^2/(40*((K:ℝ)+1)*C)
  refine ⟨c,by unfold c; positivity,max X₁ X₂,hX₁.trans (le_max_left _ _),?_⟩
  intro X hX w hw hw' P _ hpP hl hbad a ha hmul b s
  obtain ⟨τ,ht,hbad⟩ := hbad
  obtain ⟨hh,hβ,hwave⟩ := hX₂ X ((le_max_right _ _).trans hX)
  obtain ⟨h2,h3⟩ := hwave w hw'
  have hw0 : 0 < w := by linarith
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let E := fun k => err X w b s a P k ^ 2
  let M := (∑ k ∈ R X, E k)/(X:ℝ)
  change c*X ≤ ∑ k ∈ R X, E k
  by_contra! hf
  have hM : M < c := (div_lt_iff₀ hx).mpr hf
  have hbound : 40*((K:ℝ)+1)*(C*X*M) < X*ε^2 := by
    have hu := (lt_div_iff₀ (by positivity : 0 < 40*((K:ℝ)+1)*C)).mp hM
    linarith only [mul_lt_mul_of_pos_left hu hx]
  obtain ⟨p,⟨hpr,_,hps,hpE⟩,S,hS,hsub,hvol,hq⟩ :=
    hpair X ((le_max_left _ _).trans hX) E (fun _ => sq_nonneg _)
  have hstep : ∀ h ∈ S, Approx P (w*h) (7*ε) := by
    intro h hmem
    obtain ⟨q,⟨hqr,_,_,hqE⟩,hnear⟩ := hq h hmem
    obtain ⟨hlo,hhi⟩ := ratio_bounds hpr.pos hqr.pos (hsub hmem) (hnear.trans hβ)
    exact oneShift (b:=b) (s:=s) ha hmul hpP hl hw (by exact_mod_cast hK' : 0 < K)
      he hB hpr.pos hlo hhi hps hh hx hpE hqE hbound hg h2
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnear hw0.le) hBp.le).trans h3)
  have ht' : τ/w ∈ Set.Icc (0:ℝ) (1/100) :=
    ⟨div_nonneg ht.1 hw0.le,(div_le_iff₀ hw0).mpr (by linarith [ht.2,Real.pi_lt_four])⟩
  obtain ⟨u,v,huv,heq,_⟩ := hwalk S hS hsub hvol _ ht'
  have hc := combine hstep u v huv
  rw [heq,mul_div_cancel₀ _ hw0.ne'] at hc
  exact impossible hB hl hbad hc hsmall
