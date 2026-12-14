import Mathlib

lemma phaseWeighted (u : ℝ → ℕ → ℂ) (hu : ∀ N n, ‖u N n‖ ≤ 1)
    (lim : ∀ C : ℝ, 0<C → Filter.Tendsto (fun N : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊C*N⌋₊,u N n)/(N:ℂ)) Filter.atTop (nhds 0))
    (a b : ℝ) (ha : 0<a) (hab : a<b) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (Set.Icc a b)) :
    Filter.Tendsto (fun N : ℝ => (∑ n ∈ Finset.Ioc ⌊a*N⌋₊ ⌊b*N⌋₊,
      φ ((n:ℝ)/N)*u N n)/(N:ℂ)) Filter.atTop (nhds 0) := by
  have hb := ha.trans hab
  rw [Metric.tendsto_nhds]
  intro ε he
  let t := ε/(2*b)
  have ht : 0 < t := by unfold t;positivity
  obtain ⟨δ,hd,hc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ) t ht
  let S (l r N : ℝ) := Finset.Ioc ⌊l*N⌋₊ ⌊r*N⌋₊
  let w (N : ℝ) (n : ℕ) := φ ((n:ℝ)/N)*u N n
  have small (l r : ℝ) (hl : a ≤ l) (lr : l ≤ r) (hr : r ≤ b)
      (hs : r-l ≤ δ) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ N : ℝ in Filter.atTop,
      ‖∑ n ∈ S l r N, w N n‖ < (S l r N).card * t + η*N := by
    have hp := ha.trans_le hl
    have hlm := ((lim r (hp.trans_le lr)).sub (lim l hp)).const_mul (φ l)
    rw [sub_zero,mul_zero] at hlm
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ), Metric.tendsto_nhds.mp hlm η hη] with N hN h
    have cmp := Nat.floor_mono (mul_le_mul_of_nonneg_right lr hN.le)
    have eq (m : ℕ) : Finset.Icc 1 m = Finset.Ioc 0 m := by ext; simp; omega
    rw [dist_zero_right,eq,eq,← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) cmp,
      Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),add_div,add_sub_cancel_left,
      ← mul_div_assoc,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN] at h
    have c : ‖φ l * ∑ n ∈ S l r N, u N n‖ < η*N := (div_lt_iff₀ hN).mp h
    have err : ‖∑ n ∈ S l r N, (w N n - φ l * u N n)‖ ≤ (S l r N).card * t := by
      apply (norm_sum_le _ _).trans
      rw [← nsmul_eq_mul,← Finset.sum_const]
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨p,q⟩ := Finset.mem_Ioc.mp hn
      have x : l ≤ (n:ℝ)/N := (le_div_iff₀ hN).mpr (Nat.lt_of_floor_lt p).le
      have y : (n:ℝ)/N ≤ r := (div_le_iff₀ hN).mpr
        ((Nat.cast_le.mpr q).trans (Nat.floor_le (mul_nonneg (hp.le.trans lr) hN.le)))
      have g := hc _ (show (n:ℝ)/N ∈ Set.Icc a b from ⟨hl.trans x,y.trans hr⟩)
        l (show l ∈ Set.Icc a b from ⟨hl,lr.trans hr⟩)
        (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr x)];linarith)
      rw [dist_eq_norm] at g
      unfold w
      rw [← sub_mul,norm_mul]
      exact (mul_le_mul g (hu N n) (norm_nonneg _) ht.le).trans (mul_one _).le
    rw [Finset.sum_sub_distrib,← Finset.mul_sum] at err
    exact (norm_le_norm_sub_add _ _).trans_lt (add_lt_add_of_le_of_lt err c)
  have aux (k : ℕ) (r : ℝ) (ar : a ≤ r) (rb : r ≤ b) (d : r-a ≤ k*δ)
      (η : ℝ) (hη : 0 < η) :
      ∀ᶠ N : ℝ in Filter.atTop, ‖∑ n ∈ S a r N, w N n‖ < (S a r N).card * t + η*N := by
    induction k generalizing r η with
    | zero =>
      have e : r=a := by simp at d;linarith
      subst r
      filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with N hN
      simpa [S] using mul_pos hη hN
    | succ k ih =>
      let l := max a (r-δ)
      have al : a ≤ l := le_max_left _ _
      have lr : l ≤ r := max_le ar (by linarith)
      push_cast at d
      have ld : l-a ≤ k*δ := by
        have : 0 ≤ (k:ℝ)*δ := by positivity
        unfold l;rw [max_def]; split <;> linarith
      have rd : r-l ≤ δ := by have : r-δ ≤ l := le_max_right _ _; linarith
      filter_upwards [Filter.eventually_gt_atTop (0:ℝ),
        ih l al (lr.trans rb) ld (η/2) (half_pos hη),
        small l r al lr rb rd (η/2) (half_pos hη)] with N hN p q
      have e : S a r N = S a l N ∪ S l r N :=
        (Finset.Ioc_union_Ioc_eq_Ioc (Nat.floor_mono (mul_le_mul_of_nonneg_right al hN.le))
          (Nat.floor_mono (mul_le_mul_of_nonneg_right lr hN.le))).symm
      have dj : Disjoint (S a l N) (S l r N) := Finset.Ioc_disjoint_Ioc_of_le le_rfl
      rw [e,Finset.sum_union dj,Finset.card_union_of_disjoint dj,Nat.cast_add]
      apply (norm_add_le _ _).trans_lt
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((b-a)/δ)
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ),aux k b hab.le le_rfl
    ((div_lt_iff₀ hd).mp hk).le (ε/2) (half_pos he)] with N hN h
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN,div_lt_iff₀ hN]
  have bound : ((S a b N).card:ℝ) ≤ b*N := by
    unfold S
    rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  apply h.trans_le
  have m := mul_le_mul_of_nonneg_right bound ht.le
  have e : b*N*t = ε/2*N := by unfold t;field_simp
  linarith



open Filter Topology

private noncomputable def gphase (y : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)

private lemma gphase_norm (x : ℝ) : ‖gphase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma gphase_add (x y : ℝ) : gphase (x+y) = gphase x * gphase y := by
  unfold gphase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private lemma gphase_dist (x y : ℝ) :
    ‖gphase x - gphase y‖ ≤ 2*Real.pi*|x-y| := by
  have eq : gphase x - gphase y = (gphase (x-y)-1)*gphase y := by
    rw [sub_mul,← gphase_add,sub_add_cancel,one_mul]
  rw [eq,norm_mul,gphase_norm,mul_one,gphase,mul_comm _ Complex.I]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]

private lemma gphase_error {h k a N x : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hn : 0 < N) (hl : 2*h/a ≤ N) (hx : a*N ≤ x) :
    |k*N^2/x - (k*h/(2*(x/N)^2) + k*N^2/h * Real.log (1 + h/x))| ≤
      (2*|k| *h^2/a^3)/N := by
  have xp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have half : h/x ≤ 1/2 := by
    rw [div_le_iff₀ xp]
    linarith [(div_le_iff₀ ha).mp hl]
  have b : 0 < h/x := by positivity
  have u := Real.abs_log_sub_add_sum_range_le
    (show |-(h/x)| < 1 by rw [abs_neg,abs_of_pos b];linarith) 2
  rw [abs_neg,abs_of_pos b,sub_neg_eq_add] at u
  norm_num [Finset.sum_range_succ] at u
  have v : |-(h/x)+(h/x)^2/2+Real.log (1+h/x)| ≤ 2*(h/x)^3 := by
    apply u.trans
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left half (show 0 ≤ (h/x)^3 by positivity)]
  have eq : k*N^2/x - (k*h/(2*(x/N)^2) + k*N^2/h * Real.log (1 + h/x)) =
      -(k*N^2/h) * (-(h/x)+(h/x)^2/2+Real.log (1+h/x)) := by field_simp;ring
  rw [eq,abs_mul,abs_neg,abs_div,abs_mul,abs_of_pos hh,abs_of_pos (by positivity : 0 < N^2)]
  apply (mul_le_mul_of_nonneg_left v (by positivity)).trans
  calc
    _ ≤ |k| *N^2/h * (2*(h/(a*N))^3) := by gcongr
    _ = _ := by field_simp
set_option maxHeartbeats 900000 in


theorem Conjectures.Goldbach.GranvilleLogToReciprocalPhase : (by
  classical
  exact ∀ (h : ℕ) (k : ℤ) (u : ℝ → ℕ → ℂ),
    0 < h → k ≠ 0 → (∀ (N : ℝ) (n : ℕ), ‖u N n‖ ≤ 1) →
    let e : ℝ → ℂ := fun y =>
      Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)
    (∀ C : ℝ, 0 < C →
      Filter.Tendsto (fun N : ℝ => (∑ n ∈ Finset.Icc 1 ⌊C * N⌋₊,
        u N n * e ((k : ℝ) * N ^ 2 / (h : ℝ) *
          Real.log (1 + (h : ℝ) / (n : ℝ)))) / (N : ℂ))
        Filter.atTop (nhds 0)) →
    ∀ (a b : ℝ), 0 < a → a < b → ∀ φ : ℝ → ℂ,
      ContinuousOn φ (Set.Icc a b) →
      Filter.Tendsto (fun N : ℝ => (∑ n ∈ Finset.Ioc ⌊a * N⌋₊ ⌊b * N⌋₊,
        φ ((n : ℝ) / N) * u N n * e ((k : ℝ) * N ^ 2 / (n : ℝ))) / (N : ℂ))
        Filter.atTop (nhds 0)) := by
  intro h k u hh _hk hu e lim a b ha hab φ hφ
  have hp : (0:ℝ)<h := by exact_mod_cast hh
  have bp := ha.trans hab
  let w (N : ℝ) (n : ℕ) := (k:ℝ)*N^2/(h:ℝ)*Real.log (1+(h:ℝ)/(n:ℝ))
  let v (N : ℝ) (n : ℕ) := u N n * gphase (w N n)
  let c (x : ℝ) := (k:ℝ)*h/(2*x^2)
  let ψ (x : ℝ) := φ x * gphase (c x)
  have hv (N n) : ‖v N n‖ ≤ 1 := by unfold v; rw [norm_mul,gphase_norm,mul_one];exact hu N n
  have hc : ContinuousOn c (Set.Icc a b) := by
    unfold c
    refine (continuousOn_const (c := (k:ℝ)*h)).div (g := fun x : ℝ => 2*x^2) (by fun_prop) ?_
    intro x hx
    have xp := ha.trans_le hx.1
    exact (show (0:ℝ)<2*x^2 by positivity).ne'
  have hψ : ContinuousOn ψ (Set.Icc a b) := by
    apply hφ.mul
    exact (show Continuous gphase by unfold gphase;fun_prop).comp_continuousOn hc
  have t := phaseWeighted v hv lim a b ha hab ψ hψ
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have Ap : 0 ≤ A := (norm_nonneg _).trans (hA a ⟨le_rfl,hab.le⟩)
  let D := 2*|(k:ℝ)| *(h:ℝ)^2/a^3
  have dp : 0 ≤ D := by unfold D;positivity
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have z : Tendsto (fun N : ℝ => b*(A*(2*Real.pi*D))/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*(h:ℝ)/a),
    Metric.tendsto_nhds.mp t (ε/2) (half_pos he),z.eventually (gt_mem_nhds (half_pos he))]
    with N hn hl ht hz
  rw [dist_zero_right] at ht ⊢
  let s := Finset.Ioc ⌊a*N⌋₊ ⌊b*N⌋₊
  let f (n : ℕ) := φ ((n:ℝ)/N) * u N n * gphase ((k:ℝ)*N^2/n)
  let g (n : ℕ) := ψ ((n:ℝ)/N) * v N n
  have per (n : ℕ) (hn' : n ∈ s) : ‖f n-g n‖ ≤ A * (2*Real.pi*(D/N)) := by
    obtain ⟨l,r⟩ := Finset.mem_Ioc.mp hn'
    have ll : a*N ≤ (n:ℝ) := le_of_lt (Nat.lt_of_floor_lt l)
    have rr : (n:ℝ) ≤ b*N := (Nat.cast_le.mpr r).trans (Nat.floor_le (by positivity))
    have mem : (n:ℝ)/N ∈ Set.Icc a b := ⟨(le_div_iff₀ hn).mpr ll,(div_le_iff₀ hn).mpr rr⟩
    have eq : f n-g n = φ ((n:ℝ)/N)*u N n *
        (gphase ((k:ℝ)*N^2/n) - gphase (c ((n:ℝ)/N)+w N n)) := by
      unfold f g ψ v
      rw [gphase_add]
      ring
    rw [eq,norm_mul,norm_mul]
    apply mul_le_mul _ ((gphase_dist _ _).trans
      (mul_le_mul_of_nonneg_left (gphase_error hp ha hn hl ll) (by positivity))) (by positivity) Ap
    exact (mul_le_mul (hA _ mem) (hu N n) (by positivity) Ap).trans (by rw [mul_one])
  have card : (s.card:ℝ) ≤ b*N := by
    unfold s
    rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  have err : ‖(∑ n ∈ s,f n)/(N:ℂ) - (∑ n ∈ s,g n)/(N:ℂ)‖ ≤ b*(A*(2*Real.pi*D))/N := by
    rw [← sub_div,← Finset.sum_sub_distrib,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
    have y := (norm_sum_le _ _).trans (Finset.sum_le_sum per)
    rw [Finset.sum_const,nsmul_eq_mul] at y
    apply div_le_div_of_nonneg_right _ hn.le
    apply (y.trans (mul_le_mul_of_nonneg_right card (by positivity))).trans
    exact le_of_eq (by field_simp)
  change ‖(∑ n ∈ s,f n)/(N:ℂ)‖ < ε
  change ‖(∑ n ∈ s,g n)/(N:ℂ)‖ < ε/2 at ht
  linarith only [ht,hz,err,norm_le_norm_sub_add ((∑ n ∈ s,f n)/(N:ℂ)) ((∑ n ∈ s,g n)/(N:ℂ))]
