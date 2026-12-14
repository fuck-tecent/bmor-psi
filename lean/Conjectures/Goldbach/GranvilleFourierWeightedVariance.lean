import Mathlib

lemma fourierTerm (H : ℕ) (a b d : ℝ) (F : ℝ → ℕ → ℝ) (hH : 0 < H) :
    let e : ℝ → ℂ := fun y =>
      Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)
    let label : Bool → ℝ → ℕ → ℂ := fun bit N n =>
      if bit then (F N n : ℂ) else 1
    (∀ (i j : ℕ), 1 ≤ i → i ≤ H → 1 ≤ j → j ≤ H →
      ∀ (p q : Bool) (k : ℤ), k ≠ 0 →
      Filter.Tendsto (fun N : ℝ => (∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊,
        label p N (n + i) * label q N (n + j) *
          e ((k : ℝ) * N ^ 2 / (n : ℝ))) / (N : ℂ))
        Filter.atTop (nhds 0)) →
    let A : ℝ → ℕ → ℝ := fun N n =>
      (∑ i ∈ Finset.Icc 1 H, F N (n + i)) / (H : ℝ)
    ∀ k : ℤ, k≠0 → Filter.Tendsto (fun N : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊a*N⌋₊ ⌊b*N⌋₊, e ((k:ℝ)*N^2/(n:ℝ))*(((A N n-d)^2:ℝ):ℂ))/(N:ℂ))
      Filter.atTop (nhds 0) := by
  intro e label lim A k hk
  let S := Finset.Icc 1 H
  let I (N : ℝ) := Finset.Ioc ⌊a*N⌋₊ ⌊b*N⌋₊
  let g (N : ℝ) (n : ℕ) := e ((k:ℝ)*N^2/(n:ℝ))
  let good (v : ℝ → ℕ → ℂ) := Filter.Tendsto (fun N : ℝ =>
    (∑ n ∈ I N, v N n * g N n)/(N:ℂ)) Filter.atTop (nhds 0)
  have sub {v w : ℝ → ℕ → ℂ} (p : good v) (q : good w) :
      good (fun N n => v N n - (d:ℂ)*w N n) := by
    unfold good at *
    simpa only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,sub_div,mul_div_assoc,
      mul_zero,sub_zero] using p.sub (q.const_mul (d:ℂ))
  have add (v : ℕ → ℝ → ℕ → ℂ) (h : ∀ i ∈ S, good (v i)) :
      good (fun N n => ∑ i ∈ S, v i N n) := by
    have u := tendsto_finsetSum S h
    rw [Finset.sum_const_zero] at u
    apply u.congr'
    filter_upwards with N
    simp only [Finset.sum_mul,← Finset.sum_div]
    rw [Finset.sum_comm]
  let f (i : ℕ) (N : ℝ) (n : ℕ) := (F N (n+i):ℂ)-(d:ℂ)
  have pair (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      good (fun N n => f i N n * f j N n) := by
    obtain ⟨il,ir⟩ := Finset.mem_Icc.mp hi
    obtain ⟨jl,jr⟩ := Finset.mem_Icc.mp hj
    have base (p q : Bool) : good (fun N n => label p N (n+i)*label q N (n+j)) :=
      lim i j il ir jl jr p q k hk
    have v := sub (sub (base true true) (base true false))
      (sub (base false true) (base false false))
    convert v using 1
    funext N n
    simp [f,label]
    ring
  have prod : good (fun N n => ∑ i ∈ S, ∑ j ∈ S, f i N n * f j N n) :=
    add (fun i N n => ∑ j ∈ S, f i N n * f j N n) (fun i hi =>
      add (fun j N n => f i N n * f j N n) (pair i hi))
  have card : S.card=H := by simp [S,Nat.card_Icc]
  have hn : (H:ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  unfold good at prod
  have z := prod.div_const ((H:ℂ)^2)
  rw [zero_div] at z
  apply z.congr'
  filter_upwards with N
  rw [div_right_comm,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have t : (A N n:ℂ)-(d:ℂ) = (∑ i ∈ S, f i N n)/(H:ℂ) := by
    unfold A f
    rw [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,Finset.sum_sub_distrib,
      Finset.sum_const,card,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hn]
  rw [Complex.ofReal_pow,Complex.ofReal_sub,t]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  change _ = g N n * _
  ring



open Filter Topology Finset

private lemma gfwIcc (a b : ℝ) (f : ℝ → ℕ → ℂ) (hf : ∀ N n, ‖f N n‖ ≤ 1)
    (lim : Tendsto (fun N : ℝ => (∑ n ∈ Ioc ⌊a*N⌋₊ ⌊b*N⌋₊, f N n)/(N:ℂ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℝ => (∑ n ∈ Icc ⌈a*N⌉₊ ⌊b*N⌋₊, f N n)/(N:ℂ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have sm : Tendsto (fun N : ℝ => 1/N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ),Metric.tendsto_nhds.mp lim (ε/2) (half_pos he),
    sm.eventually (gt_mem_nhds (half_pos he))] with N hn h u
  rw [dist_zero_right] at h ⊢
  let S := Ioc ⌊a*N⌋₊ ⌊b*N⌋₊
  let T := Icc ⌈a*N⌉₊ ⌊b*N⌋₊
  have st : S ⊆ T := by
    intro n h
    obtain ⟨p,q⟩ := mem_Ioc.mp h
    exact mem_Icc.mpr ⟨(Nat.ceil_le_floor_add_one _).trans p,q⟩
  have sub : T \ S ⊆ {⌊a*N⌋₊} := by
    intro n h
    obtain ⟨i,j⟩ := mem_sdiff.mp h
    obtain ⟨p,q⟩ := mem_Icc.mp i
    have t := Nat.floor_le_ceil (a*N)
    have r : ¬ ⌊a*N⌋₊ < n := fun l => j (mem_Ioc.mpr ⟨l,q⟩)
    exact mem_singleton.mpr (by omega)
  have sz : (T \ S).card ≤ 1 := (card_le_card sub).trans (by simp)
  have rest : ‖(∑ n ∈ T \ S, f N n)/(N:ℂ)‖ ≤ 1/N := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    apply le_trans (norm_sum_le _ _)
    apply le_trans (sum_le_sum (fun n _ => hf N n))
    simpa using (show ((T \ S).card:ℝ) ≤ 1 by exact_mod_cast sz)
  change ‖(∑ n ∈ T,f N n)/(N:ℂ)‖ < ε
  rw [← sum_sdiff st,add_div]
  exact (norm_add_le _ _).trans_lt (by linarith only [h,rest,u])

set_option maxHeartbeats 700000 in
private lemma gfwLimit (a b μ : ℝ) (W : ℝ → ℝ) (ha : 0 < a) (hab : a < b)
    (e : ℝ → ℂ) (e0 : e 0=1) (en : ∀ x, ‖e x‖ = 1)
    (approxW : ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (A : ℤ → ℂ),
      ‖A 0 - (μ : ℂ)‖ ≤ ε ∧ ∀ z : ℝ,
        ‖(W z : ℂ) - ∑ k ∈ Icc (-(K : ℤ)) (K : ℤ), A k * e ((k : ℝ) * z)‖ ≤ ε)
    (v : ℝ → ℕ → ℝ) (hv : ∀ N n, |v N n| ≤ 1)
    (lim : ∀ k : ℤ, k ≠ 0 → Tendsto (fun N : ℝ =>
      (∑ n ∈ Ioc ⌊a*N⌋₊ ⌊b*N⌋₊, e ((k:ℝ)*N^2/(n:ℝ))*(v N n:ℂ))/(N:ℂ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℝ => (∑ n ∈ Icc ⌈a*N⌉₊ ⌊b*N⌋₊, (W (N^2/(n:ℝ))-μ)*v N n)/N)
      atTop (𝓝 0) := by
  let I (N : ℝ) := Icc ⌈a*N⌉₊ ⌊b*N⌋₊
  have bp := ha.trans hab
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := ε/(4*b)
  have tp : 0 < t := by unfold t;positivity
  obtain ⟨K,A,hA,hW⟩ := approxW t tp
  let S := Icc (-(K:ℤ)) (K:ℤ)
  let P (x : ℝ) := ∑ k ∈ S.erase 0, A k * e ((k:ℝ)*x)
  have pe (x : ℝ) : ‖((W x:ℂ)-μ)-P x‖ ≤ 2*t := by
    have mem : (0:ℤ) ∈ S := mem_Icc.mpr (by omega)
    have r := hW x
    rw [← add_sum_erase S _ mem,Int.cast_zero,zero_mul,e0,mul_one] at r
    change ‖(W x:ℂ)-(A 0 + P x)‖ ≤ t at r
    rw [show (W x:ℂ)-μ-P x = ((W x:ℂ)-(A 0+P x))+(A 0-μ) by ring]
    exact (norm_add_le _ _).trans (by linarith)
  let g (k : ℤ) (N : ℝ) (n : ℕ) := e ((k:ℝ)*N^2/(n:ℝ))*(v N n:ℂ)
  have gn (k : ℤ) (N : ℝ) (n : ℕ) : ‖g k N n‖ ≤ 1 := by
    unfold g
    rw [norm_mul,en,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact hv N n
  have m : Tendsto (fun N : ℝ => ∑ k ∈ S.erase 0, A k * ((∑ n ∈ I N,g k N n)/(N:ℂ)))
      atTop (𝓝 (∑ k ∈ S.erase 0, A k * (0:ℂ))) :=
    tendsto_finsetSum _ (fun k hk => (gfwIcc a b (g k) (gn k)
      (lim k (mem_erase.mp hk).1)).const_mul (A k))
  simp only [mul_zero,sum_const_zero] at m
  let Q (N : ℝ) (n : ℕ) := P (N^2/(n:ℝ)) * (v N n:ℂ)
  have q : Tendsto (fun N : ℝ => (∑ n ∈ I N,Q N n)/(N:ℂ)) atTop (𝓝 0) := by
    apply m.congr'
    filter_upwards with N
    simp only [Q,P,g,sum_mul,mul_div_assoc,← mul_assoc,mul_sum,Finset.sum_div]
    rw [sum_comm]
  filter_upwards [eventually_gt_atTop (0:ℝ),Metric.tendsto_nhds.mp q (ε/2) (half_pos he)] with N hn h
  rw [dist_zero_right] at h ⊢
  let X (n : ℕ) := ((W (N^2/(n:ℝ)):ℂ)-μ)*(v N n:ℂ)
  have bound (n : ℕ) : ‖X n-Q N n‖ ≤ 2*t := by
    unfold X Q
    rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (pe _) (hv N n) (abs_nonneg _) (by positivity)).trans (by rw [mul_one])
  have sz : ((I N).card:ℝ) ≤ b*N := by
    have h0 : 1 ≤ ⌈a*N⌉₊ := Nat.ceil_pos.mpr (by positivity)
    unfold I
    rw [Nat.card_Icc]
    exact (Nat.cast_le.mpr (by omega : ⌊b*N⌋₊+1-⌈a*N⌉₊ ≤ ⌊b*N⌋₊)).trans (Nat.floor_le (by positivity))
  have err : ‖(∑ n ∈ I N,X n)/(N:ℂ)-(∑ n ∈ I N,Q N n)/(N:ℂ)‖ ≤ ε/2 := by
    rw [← sub_div,← sum_sub_distrib,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
    apply (div_le_iff₀ hn).mpr
    have u := (norm_sum_le _ _).trans (sum_le_sum (fun n (_ : n ∈ I N) => bound n))
    rw [sum_const,nsmul_eq_mul] at u
    apply (u.trans (mul_le_mul_of_nonneg_right sz (by positivity))).trans
    unfold t
    exact le_of_eq (by field_simp; norm_num)
  rw [← Complex.norm_real]
  push_cast
  change ‖(∑ n ∈ I N,X n)/(N:ℂ)‖ < ε
  linarith only [h,err,norm_le_norm_sub_add ((∑ n ∈ I N,X n)/(N:ℂ)) ((∑ n ∈ I N,Q N n)/(N:ℂ))]

set_option maxHeartbeats 700000 in

theorem Conjectures.Goldbach.GranvilleFourierWeightedVariance : (by
  classical
  exact ∀ (H : ℕ) (a b d μ : ℝ) (F : ℝ → ℕ → ℝ) (W : ℝ → ℝ),
    0 < H → 0 < a → a < b → 0 ≤ d → d ≤ 1 →
    (∀ (N : ℝ) (n : ℕ), 0 ≤ F N n ∧ F N n ≤ 1) →
    let e : ℝ → ℂ := fun y =>
      Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)
    let label : Bool → ℝ → ℕ → ℂ := fun bit N n =>
      if bit then (F N n : ℂ) else 1
    (∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (A : ℤ → ℂ),
      ‖A 0 - (μ : ℂ)‖ ≤ ε ∧ ∀ z : ℝ,
        ‖(W z : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          A k * e ((k : ℝ) * z)‖ ≤ ε) →
    (∀ (i j : ℕ), 1 ≤ i → i ≤ H → 1 ≤ j → j ≤ H →
      ∀ (p q : Bool) (k : ℤ), k ≠ 0 →
      Filter.Tendsto (fun N : ℝ => (∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊,
        label p N (n + i) * label q N (n + j) *
          e ((k : ℝ) * N ^ 2 / (n : ℝ))) / (N : ℂ))
        Filter.atTop (nhds 0)) →
    let I : ℝ → Finset ℕ := fun N => Finset.Icc ⌈a * N⌉₊ ⌊b * N⌋₊
    let A : ℝ → ℕ → ℝ := fun N n =>
      (∑ i ∈ Finset.Icc 1 H, F N (n + i)) / (H : ℝ)
    Filter.Tendsto (fun N : ℝ =>
      (∑ n ∈ I N, (W (N ^ 2 / (n : ℝ)) - μ) * (A N n - d) ^ 2) / N)
      Filter.atTop (nhds 0)) := by
  intro H a b d μ F W hH ha hab hd hd1 hF e label approxW lim I A
  let v (N : ℝ) (n : ℕ) := (A N n-d)^2
  have hv (N : ℝ) (n : ℕ) : |v N n| ≤ 1 := by
    have p : 0 ≤ A N n := div_nonneg (sum_nonneg (fun i _ => (hF N (n+i)).1)) (Nat.cast_nonneg _)
    have q : A N n ≤ 1 := by
      apply (div_le_iff₀ (by positivity : (0:ℝ)<H)).mpr
      apply le_trans (sum_le_sum (s:=Icc 1 H) (fun i _ => (hF N (n+i)).2))
      simp [Nat.card_Icc]
    unfold v
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (show 0 ≤ 1-(A N n-d) by linarith)
      (show 0 ≤ 1+(A N n-d) by linarith)]
  exact gfwLimit a b μ W ha hab e (by simp [e])
    (fun _ => Complex.norm_exp_ofReal_mul_I _) approxW v hv
    (fourierTerm H a b d F hH lim)
