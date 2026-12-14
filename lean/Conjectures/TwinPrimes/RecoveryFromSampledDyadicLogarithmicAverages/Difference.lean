import Conjectures.TwinPrimes.RecoveryFromSampledDyadicLogarithmicAverages.Basics

namespace DyadicRec
open Finset Filter
noncomputable section
open scoped Classical Topology

theorem dyT_interval (a : ℕ → ℕ) {x y : ℕ} (hxy : x ≤ y) :
    D a y - D a x = ∑ i ∈ Finset.Ioc x y, err a i / i := by
  have hs : Finset.Icc 1 x ⊆ Finset.Icc 1 y := by
    intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  have he : Finset.Icc 1 y \ Finset.Icc 1 x = Finset.Ioc x y := by
    ext i
    rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  unfold D
  rw [← sum_sdiff_eq_sub hs, he]

theorem dyT_width {n u v s S : ℕ} {p R : ℝ}
    (hp : 0 < p) (hs : 1 ≤ S) (hs1 : S ≤ s) (hs2 : s ≤ 2*S)
    (hn : 16*S ≤ n) (huv : u ≤ v)
    (hr : 2*(S:ℝ) ≤ R) (hw : (v:ℝ)-u ≤ 4*R*(n:ℝ)^p) :
    ((Finset.Ioc (u/s) (v/s)).card:ℝ) ≤ 5*R*(n:ℝ)^p/S := by
  have hs' : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hr' : 0 < R := by linarith
  have hp' := Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)) hp.le
  have h₁ : (v/s-u/s)*S + u ≤ v + 2*S := by
    have ha : u < (u/s+1)*s :=
      (Nat.div_lt_iff_lt_mul (show 0 < s by omega)).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul, Nat.one_mul] at ha
    have hb := Nat.div_mul_le_self v s
    apply (Nat.add_le_add_right (Nat.mul_le_mul_left (v/s-u/s) hs1) u).trans
    rw [Nat.sub_mul]
    omega
  have h₂ : (((v/s-u/s:ℕ):ℝ)) * S + u ≤ (v:ℝ) + 2*S := by exact_mod_cast h₁
  rw [Nat.card_Ioc]
  apply (le_div_iff₀ hs').mpr
  linarith only [h₂, hw, hr, mul_le_mul_of_nonneg_left hp' hr'.le]

theorem dyT_index {n u v s S i : ℕ} (hs1 : S ≤ s) (hs2 : s ≤ 2*S)
    (hu : n ≤ 2*u) (hv : v < 2*n) (hs3 : 2 ≤ s) (hi : i ∈ Finset.Ioc (u/s) (v/s)) :
    0 < i ∧ i < n ∧ n ≤ i * (4*S) ∧ i * S ≤ 2*n := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
  have hu' : u < i*s := (Nat.div_lt_iff_lt_mul (by omega)).mp ha
  have hv' : i*s ≤ v := (Nat.mul_le_mul_right s hb).trans (Nat.div_mul_le_self v s)
  have h₁ := Nat.mul_le_mul_left i hs3
  have h₂ := Nat.mul_le_mul_left i hs1
  have h₃ := Nat.mul_le_mul_left i hs2
  rw [show i*(2*S) = 2*(i*S) by ring] at h₃
  rw [show i*(4*S) = 4*(i*S) by ring]
  exact ⟨Nat.zero_lt_of_lt ha, by omega, by omega, by omega⟩

theorem dyT_power {n i S : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hs : 1 ≤ S) (hi : i * S ≤ 2*n) :
    (i:ℝ)^p ≤ 2*(n:ℝ)^p/(S:ℝ)^p := by
  have hs' : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S by omega)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hs' p)).mpr
  rw [← Real.mul_rpow (by positivity) hs'.le]
  have ht : (2:ℝ)^p ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp1.le).trans_eq (Real.rpow_one _)
  calc
    _ ≤ (2*(n:ℝ))^p := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hi) hp.le
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right ht (by positivity)

theorem tail {a : ℕ → ℕ} {n u v s S : ℕ} {p K R : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hk : 1 ≤ K) (hs : 1 ≤ S) (hs1 : S ≤ s) (hs2 : s ≤ 2*S)
    (hn : 16*S ≤ n) (hu : n ≤ 2*u) (hv : v < 2*n) (huv : u ≤ v)
    (hr : 2*(S:ℝ) ≤ R) (hw : (v:ℝ)-u ≤ 4*R*(n:ℝ)^p)
    (hprev : ∀ i : ℕ, 0 < i → i < n → |err a i| ≤ K*(i:ℝ)^p) (hs3 : 2 ≤ s) :
    |D a (v/s) - D a (u/s)| ≤ 100*R/(S:ℝ)^p * (K*(n:ℝ)^p*(n:ℝ)^p/n) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs' : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hk' : 0 < K := by linarith only [hk]
  have hr' : 0 < R := by linarith only [hs', hr]
  rw [dyT_interval a (Nat.div_le_div_right huv)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.Ioc (u/s) (v/s), K*(2*(n:ℝ)^p/(S:ℝ)^p) / ((n:ℝ)/(4*S)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi₀,hi₁,hi₂,hi₃⟩ := dyT_index hs1 hs2 hu hv hs3 hi
      have hL : (n:ℝ)/(4*S) ≤ i :=
        (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hi₂)
      have hU := (hprev i hi₀ hi₁).trans
        (mul_le_mul_of_nonneg_left (dyT_power hp hp1 hs hi₃) hk'.le)
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      exact div_le_div₀ (by positivity) hU (by positivity) hL
    _ ≤ (5*R*(n:ℝ)^p/S) * (K*(2*(n:ℝ)^p/(S:ℝ)^p) / ((n:ℝ)/(4*S))) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (dyT_width hp hs hs1 hs2 hn huv hr hw) (by positivity)
    _ = 40*R/(S:ℝ)^p * (K*(n:ℝ)^p*(n:ℝ)^p/n) := by
      field_simp
      ring
    _ ≤ _ := by gcongr; norm_num

theorem compare_err {n y S : ℕ} {K p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hk : 1 ≤ K)
    (hn : 0 < n) (hy : n ≤ 8*S*y) (hu : y ≤ 2*n) :
    K*(y:ℝ)^(2*p-1) ≤ 32*S * (K*(n:ℝ)^p*(n:ℝ)^p/n) := by
  have yp : 0 < y := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hy; omega)
  have yn : (n:ℝ) ≤ 8*S*y := by exact_mod_cast hy
  have pp : (y:ℝ)^p ≤ 2*(n:ℝ)^p := by
    calc
      _ ≤ (2*(n:ℝ))^p := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) hp.le
      _ = (2:ℝ)^p*(n:ℝ)^p := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp1.le).trans
          (by rw [Real.rpow_one])
  have kp : 0 < K := by linarith
  rw [two_mul,Real.rpow_sub_one (by positivity : (y:ℝ) ≠ 0),
    Real.rpow_add (by positivity : (0:ℝ) < y),← mul_div_assoc,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ K*(2*(n:ℝ)^p*(2*(n:ℝ)^p))*(8*S*y) := by gcongr
    _ = _ := by ring

theorem step_scale {a : ℕ → ℕ} {ν p α B K : ℝ} {n y S N : ℕ}
    (hp : 0 < p) (hp1 : p < 1) (hap : 1-α/2 ≤ p) (hv : 0 < ν)
    (hb : 1 ≤ B) (hk : 1 ≤ K) (hs : 1 ≤ S) (hn : 0 < n)
    (lo : n ≤ 2*y) (hi : y < 2*n)
    (hN : 4*S*(N+1) ≤ n)
    (sample : ∃ j : ℕ, 0 < j ∧ y = 4*samp ν j)
    (hy : ∀ j : ℕ, 0 < j → |step a (4*samp ν j)| ≤ B*(samp ν j:ℝ)^(1-α))
    (approx' : ∀ u : ℕ, N ≤ u → u < n → |step a u| ≤ B*K*(u:ℝ)^(2*p-1))
    {s : ℕ} (hs0 : 1 ≤ s) (hs1 : s ≤ S) :
    |step a (y/s)| ≤ 32*S*B * (K*(n:ℝ)^p*(n:ℝ)^p/n) := by
  have bp : 0 < B := by linarith
  have main (u : ℕ) (hl : n ≤ 8*S*u) (hh : u ≤ 2*n) :
      B*K*(u:ℝ)^(2*p-1) ≤ 32*S*B * (K*(n:ℝ)^p*(n:ℝ)^p/n) := by
    linarith only [mul_le_mul_of_nonneg_left (compare_err hp hp1 hk hn hl hh) bp.le]
  rcases hs0.eq_or_lt with e|e
  · obtain ⟨j,hj,hye⟩ := sample
    rw [← e,Nat.div_one,hye]
    have hsucc : 1 ≤ samp ν j := pos_samp ν hv hj
    refine (hy j hj).trans (le_trans ?_ (main (samp ν j) ?_ ?_))
    · have cmp := Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ) ≤ samp ν j by exact_mod_cast hsucc) (show 1-α ≤ 2*p-1 by linarith)
      exact mul_le_mul (by nlinarith) cmp (by positivity) (by nlinarith)
    · have l : samp ν j ≤ S*samp ν j := Nat.le_mul_of_pos_left _ hs
      linarith
    · omega
  · let u := y/s
    have bound : y < (u+1)*s := (Nat.div_lt_iff_lt_mul hs0).mp (Nat.lt_succ_self _)
    have ub : y < (u+1)*S := bound.trans_le (Nat.mul_le_mul_left _ hs1)
    have un : N ≤ u := by
      by_contra! bad
      nlinarith [Nat.mul_le_mul_right S (show u+1 ≤ N by omega)]
    have up : 1 ≤ u := by
      by_contra! bad
      have h0 : u = 0 := by omega
      rw [h0] at ub
      nlinarith
    have hu : u < n := (Nat.div_lt_iff_lt_mul hs0).mpr
      (hi.trans_le (by nlinarith [Nat.mul_le_mul_left n (show 2 ≤ s by omega)]))
    exact (approx' u un hu).trans (main u (by nlinarith [Nat.mul_le_mul_right S up]) (by omega))

theorem dyadic_error (f : ℕ → ℝ) (q : ℕ) {M : ℝ} (h0 : 0 ≤ M)
    (h : ∀ j : ℕ, j < q → |f j - 2*f (j+1) + f (j+2)| ≤ M) :
    |f 0 - ((q:ℝ)+1)*f q + (q:ℝ)*f (q+1)| ≤ ((q:ℝ)+1)^2*M := by
  induction q with
  | zero => simpa using h0
  | succ q ih =>
    have h' := ih fun j hj => h j (by omega)
    have he := h q (by omega)
    rw [abs_le] at h' he ⊢
    push_cast
    have hm : 0 ≤ (q:ℝ)*M := by positivity
    constructor
    · linarith only [h'.1, mul_le_mul_of_nonneg_left he.1 (show 0 ≤ (q:ℝ)+1 by positivity),h0,hm]
    · linarith only [h'.2, mul_le_mul_of_nonneg_left he.2 (show 0 ≤ (q:ℝ)+1 by positivity),h0,hm]

theorem choose_depth {p : ℝ} (hp : 0 < p) :
    ∃ q : ℕ, 1 ≤ q ∧ 1600*(2*(q:ℝ)+1) ≤ ((2^q:ℕ):ℝ)^p := by
  have pos := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hp
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 pos
  obtain ⟨q,hq,h1⟩ := ((h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4800))).and
    (eventually_ge_atTop 1)).exists
  refine ⟨q,h1,?_⟩
  have e : ((2^q:ℕ):ℝ)^p = ((2:ℝ)^p)^q := by
    push_cast
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        mul_comm,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  change (q:ℝ)^1/((2:ℝ)^p)^q < 1/4800 at hq
  rw [pow_one,div_lt_iff₀ (by positivity)] at hq
  rw [e]
  linarith [show (1:ℝ) ≤ q by exact_mod_cast h1]

theorem pull_back {a : ℕ → ℕ} {u v q : ℕ} {B S R H P : ℝ}
    (hH : 0 < H) (hs : 0 < S) (hp : 0 < P) (hb : 1 ≤ B) (hr : 0 < R)
    (one : ((q:ℝ)+1)^2*(64*S*B) ≤ R/16) (two : 1600*(2*(q:ℝ)+1) ≤ P)
    (left : ∀ j : ℕ, j < q → |step a (u/2^j)| ≤ 32*S*B*H)
    (right : ∀ j : ℕ, j < q → |step a (v/2^j)| ≤ 32*S*B*H)
    (ends : ∀ j : ℕ, q ≤ j → j ≤ q+1 →
      |D a (v/2^j) - D a (u/2^j)| ≤ 100*R/P * H) :
    |D a v - D a u| < R*H/4 := by
  let f := fun j : ℕ => D a (v/2^j) - D a (u/2^j)
  have he (j : ℕ) (hj : j < q) :
      |f j - 2*f (j+1) + f (j+2)| ≤ 64*S*B*H := by
    have hv := abs_le.mp (right j hj)
    have hu := abs_le.mp (left j hj)
    unfold step at hv hu
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul] at hv hu
    have d2 : (2:ℕ)^(j+2) = 2^j*4 := by rw [pow_add]; norm_num
    simp only [f,d2,pow_succ]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have bpos : 0 < B := by linarith
  have hq := abs_le.mp (dyadic_error f q (by positivity) he)
  have a0 : |f q| ≤ 100*R/P*H := ends q le_rfl (by omega)
  have a1 : |f (q+1)| ≤ 100*R/P*H := ends (q+1) (by omega) le_rfl
  have ha := abs_le.mp a0
  have hd := abs_le.mp a1
  have s1 := mul_le_mul_of_nonneg_right one hH.le
  have s2 : (2*(q:ℝ)+1)*(100*R/P)*H ≤ R/16*H := by
    apply mul_le_mul_of_nonneg_right _ hH.le
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right two hr.le]
  have le0 := mul_le_mul_of_nonneg_left ha.1 (show 0 ≤ (q:ℝ)+1 by positivity)
  have le1 := mul_le_mul_of_nonneg_left ha.2 (show 0 ≤ (q:ℝ)+1 by positivity)
  have le2 := mul_le_mul_of_nonneg_left hd.1 (show 0 ≤ (q:ℝ) by positivity)
  have le3 := mul_le_mul_of_nonneg_left hd.2 (show 0 ≤ (q:ℝ) by positivity)
  have pRH := mul_pos hr hH
  have eq : D a v - D a u = f 0 := by simp [f]
  rw [eq]
  exact abs_lt.mpr ⟨by linarith only [hq.1,le0,le3,s1,s2,pRH],
    by linarith only [hq.2,le1,le2,s1,s2,pRH]⟩

theorem monoA (a : ℕ → ℕ) : Monotone (A a) := by
  intro i j h
  unfold A
  exact_mod_cast sum_le_sum_of_subset (Icc_subset_Icc_right h)

theorem on_window {a : ℕ → ℕ} {u v n : ℕ} {R K X : ℝ} (hn : 0 < n) (hv : v < 2*n)
    (huv : u ≤ v) (xr : 0 < R) (xp : 0 < X) (hk : 8*R ≤ K)
    (hw : R*X ≤ (v:ℝ)-u) (h1 : (v:ℝ)-n ≤ 4*R*X) (h2 : (n:ℝ)-u ≤ 4*R*X)
    (hbad : K*X < |err a n|) (hpos : 0 ≤ err a n → n ≤ u)
    (hneg : ¬0 ≤ err a n → v ≤ n) :
    R*(K*X*X/n)/4 ≤ |D a v - D a u| := by
  let L := K*X/(4*n)
  have kp : 0 < K := by linarith
  have np : (0:ℝ) < n := by positivity
  have lp : 0 < L := by unfold L; positivity
  have bot : R*(K*X*X/n)/4 ≤ ∑ _i ∈ Ioc u v, L := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub huv]
    calc
      _ = R*X*L := by unfold L; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw lp.le
  have half (i : ℕ) (hi : i ∈ Ioc u v) : L*(i:ℝ) ≤ K*X/2 := by
    have ht : (i:ℝ) ≤ 2*n := by exact_mod_cast ((mem_Ioc.mp hi).2.trans hv.le)
    calc
      _ ≤ L*(2*n:ℝ) := mul_le_mul_of_nonneg_left ht lp.le
      _ = _ := by unfold L; field_simp; ring
  have hkx := mul_le_mul_of_nonneg_right hk xp.le
  rw [Dinterval _ huv]
  by_cases h : 0 ≤ err a n
  · rw [abs_of_nonneg h] at hbad
    apply le_trans (b := ∑ i ∈ Ioc u v, err a i / i) _ (le_abs_self _)
    apply bot.trans
    apply sum_le_sum
    intro i hi
    obtain ⟨l,r⟩ := mem_Ioc.mp hi
    have ip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
    apply (le_div_iff₀ ip).mpr
    apply (half i hi).trans
    have hm := monoA a ((hpos h).trans l.le)
    have e : (i:ℝ) ≤ v := by exact_mod_cast r
    unfold err at *
    linarith
  · rw [abs_of_neg (lt_of_not_ge h)] at hbad
    apply le_trans (b := -(∑ i ∈ Ioc u v, err a i / i)) _ (neg_le_abs _)
    rw [← sum_neg_distrib]
    apply bot.trans
    apply sum_le_sum
    intro i hi
    obtain ⟨l,r⟩ := mem_Ioc.mp hi
    have ip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
    rw [← neg_div]
    apply (le_div_iff₀ ip).mpr
    apply (half i hi).trans
    have hm := monoA a (r.trans (hneg h))
    have e : (u:ℝ) ≤ i := by exact_mod_cast l.le
    unfold err at *
    linarith

end
end DyadicRec
