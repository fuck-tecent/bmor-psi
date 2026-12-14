import Conjectures.TwinPrimes.RecoveryFromSampledDyadicLogarithmicAverages.Basics

namespace DyadicRec
open Finset Filter
noncomputable section
open scoped Classical Topology

theorem dm_increment {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hr : 1 ≤ r) :
    y ^ r - x ^ r ≤ r * (y - x) * y ^ (r - 1) := by
  have hs : -1 ≤ x/y - 1 := by linarith [div_nonneg hx hy.le]
  have h := one_add_mul_self_le_rpow_one_add hs hr
  rw [show 1 + (x/y - 1) = x/y by ring, Real.div_rpow hx hy.le,
    le_div_iff₀ (Real.rpow_pos_of_pos hy r)] at h
  rw [Real.rpow_sub_one hy.ne']
  have he : r * (y - x) * (y^r/y) = y^r - (1 + r * (x/y - 1)) * y^r := by
    field_simp
    ring
  rw [he]
  exact sub_le_sub_left h _

theorem dm_power {ν p k n : ℝ} (hv : 0 < ν) (hv1 : ν ≤ 1) (hvp : 1-ν ≤ p)
    (hn : 1 ≤ n) (hk : 0 ≤ k) (hkn : k ≤ 3 * n^ν) :
    k^(1/ν-1) ≤ (3:ℝ)^(1/ν-1) * n^p := by
  have hn0 := zero_le_one.trans hn
  have hr : 1 ≤ 1/ν := (le_div_iff₀ hv).mpr (by simpa using hv1)
  calc
    _ ≤ (3 * n^ν) ^ (1/ν-1) := Real.rpow_le_rpow hk hkn (sub_nonneg.mpr hr)
    _ = (3:ℝ)^(1/ν-1) * n^(1-ν) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (Real.rpow_nonneg hn0 ν),
        ← Real.rpow_mul hn0, show ν * (1/ν-1) = 1-ν by field_simp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hvp)
      (by positivity)

theorem dm_width {ν p : ℝ} (hv : 0 < ν) (hv1 : ν ≤ 1) (hp : 0 < p) (hvp : 1-ν ≤ p)
    (j k n : ℕ) (hn : 1 ≤ (n:ℝ)) (hk : k = j+2) (hkn : (k:ℝ) ≤ 3 * (n:ℝ)^ν) :
    4*(samp ν k:ℝ) - 4*(samp ν j:ℝ) ≤
      (4 + 8*(1/ν)*(3:ℝ)^(1/ν-1)) * (n:ℝ)^p := by
  have hr : 1 ≤ 1/ν := (le_div_iff₀ hv).mpr (by simpa using hv1)
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (k:ℝ) - (j:ℝ) = 2 := by rw [hk]; push_cast; ring
  have h := dm_increment (Nat.cast_nonneg j) hk0 hr
  rw [hk2] at h
  have hb := dm_power hv hv1 hvp hn hk0.le hkn
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ (1/ν)*2 by positivity)
  have hl := Nat.lt_floor_add_one ((j:ℝ)^(1/ν))
  have hu := Nat.floor_le (Real.rpow_nonneg hk0.le (1/ν))
  unfold samp
  linarith only [h.trans hb', hl, hu, Real.one_le_rpow hn hp.le]

theorem mesh {ν p : ℝ} (hv : 0 < ν) (hv1 : ν ≤ 1) (hp : 0 < p) (hp1 : p < 1)
    (hvp : 1-ν ≤ p) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ j k : ℕ, 0 < j ∧ 0 < k ∧
      4*samp ν j ≤ n ∧ n ≤ 4*samp ν k ∧ (n:ℝ)-4*samp ν j ≤ B*(n:ℝ)^p ∧
      4*(samp ν k:ℝ)-(n:ℝ) ≤ B*(n:ℝ)^p := by
  have _ := hp1
  refine ⟨4 + 8*(1/ν)*(3:ℝ)^(1/ν-1), ?_, 4, ?_⟩
  · exact le_add_of_le_of_nonneg (by norm_num) (by positivity)
  intro n hn
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by linarith
  have hn0 : (0:ℝ) ≤ (n:ℝ)/4 := by positivity
  let t := ((n:ℝ)/4)^ν
  let j := ⌊t⌋₊
  let k := j+2
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith) hv.le
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hj : 0 < j := Nat.floor_pos.mpr ht
  have hkt : t + 1 ≤ (k:ℝ) := by
    have hh : t < (j:ℝ)+1 := Nat.lt_floor_add_one t
    unfold k
    push_cast
    linarith
  have hjt : (j:ℝ) ≤ t := Nat.floor_le ht0
  have hkn : (k:ℝ) ≤ 3 * (n:ℝ)^ν := by
    have ht' : t ≤ (n:ℝ)^ν := Real.rpow_le_rpow hn0 (by linarith) hv.le
    unfold k
    push_cast
    linarith
  have hr : 1 ≤ 1/ν := (le_div_iff₀ hv).mpr (by simpa using hv1)
  have ht' : t^(1/ν) = (n:ℝ)/4 := by
    unfold t
    rw [← Real.rpow_mul hn0, mul_one_div_cancel hv.ne', Real.rpow_one]
  have hlow : 4 * (samp ν j:ℝ) ≤ (n:ℝ) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg j) hjt (zero_le_one.trans hr)
    rw [ht'] at h1
    have h2 := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) (1/ν))
    unfold samp
    linarith
  have hupp : (n:ℝ) ≤ 4 * (samp ν k:ℝ) := by
    have h1 := Real.add_rpow_le_rpow_add ht0 (zero_le_one' ℝ) hr
    rw [ht', Real.one_rpow] at h1
    have h2 := Real.rpow_le_rpow (show 0 ≤ t+1 by linarith) hkt (zero_le_one.trans hr)
    have h3 := Nat.lt_floor_add_one ((k:ℝ)^(1/ν))
    unfold samp
    linarith
  have hw := dm_width hv hv1 hp hvp j k n hn1 rfl hkn
  exact ⟨j, k, hj, by omega, by exact_mod_cast hlow, by exact_mod_cast hupp,
    by linarith only [hw, hupp], by linarith only [hw, hlow]⟩

theorem dm_D_eq (a : ℕ → ℕ) (n : ℕ) : D a n = F a n - n := by
  calc
    _ = ∑ i ∈ Finset.Icc 1 n, (A a i / i - 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : (0:ℝ) < i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
      rw [err, sub_div, div_self hi0.ne']
    _ = _ := by rw [Finset.sum_sub_distrib]; simp [F]

theorem dm_sample (a : ℕ → ℕ) (s : ℕ) :
    step a (4*s) = F a (4*s)-2*F a (2*s)+F a s-s := by
  rw [step, show 4*s/2 = 2*s by omega, show 4*s/4 = s by omega]
  simp only [dm_D_eq, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem dm_D_Ioc (a : ℕ → ℕ) {u v : ℕ} (huv : u ≤ v) :
    D a v - D a u = ∑ i ∈ Finset.Ioc u v, err a i / i := by
  have hs : Finset.Icc 1 v = Finset.Icc 1 u ∪ Finset.Ioc u v := by
    ext i
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Finset.Icc 1 u) (Finset.Ioc u v) := by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    exact not_lt.mpr (mem_Icc.mp hi).2 (mem_Ioc.mp hi').1
  rw [D, D, hs, sum_union hd, add_sub_cancel_left]

theorem dm_ratio {e f i n : ℝ} (he : 0 ≤ e) (hef : e ≤ f)
    (hi : 0 < i) (hn : 0 < n) (h8 : n ≤ 8*i) : e/i ≤ 8*f/n := by
  rw [div_le_div_iff₀ hi hn]
  calc
    _ ≤ f * n := mul_le_mul_of_nonneg_right hef hn.le
    _ ≤ f * (8*i) := mul_le_mul_of_nonneg_left h8 (he.trans hef)
    _ = _ := by ring

theorem dm_bound {a : ℕ → ℕ} {p B K : ℝ} {n u v : ℕ} (hp : 0 < p) (hK : 1 ≤ K)
    (hn : 0 < n) (huv : u ≤ v) (hvn : v ≤ n) (hu : n ≤ 8*u)
    (hw : (v:ℝ)-u ≤ B*(n:ℝ)^p)
    (he : ∀ i : ℕ, 0 < i → i ≤ n → |err a i| ≤ K*(i:ℝ)^p) :
    |D a v - D a u| ≤ 8*B*K*(n:ℝ)^(2*p-1) := by
  have hK0 := zero_le_one.trans hK
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [dm_D_Ioc a huv]
  calc
    _ ≤ ∑ i ∈ Finset.Ioc u v, |err a i / i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.Ioc u v, 8*(K*(n:ℝ)^p)/(n:ℝ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hui, hiv⟩ := Finset.mem_Ioc.mp hi
      have hi0 : 0 < i := by omega
      have hin := hiv.trans hvn
      have hei := (he i hi0 hin).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg i) (show (i:ℝ) ≤ n by exact_mod_cast hin) hp.le) hK0)
      rw [abs_div, Nat.abs_cast]
      exact dm_ratio (abs_nonneg _) hei (by exact_mod_cast hi0) hn0
        (by exact_mod_cast (show n ≤ 8*i by omega))
    _ ≤ B*(n:ℝ)^p * (8*(K*(n:ℝ)^p)/(n:ℝ)) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub huv]
      exact mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by
      rw [Real.rpow_sub_one hn0.ne', two_mul p, Real.rpow_add hn0]
      ring

theorem dm_samp_bound {α p : ℝ} {s n : ℕ} (ha2 : α < 2) (hap : 1-α/2 ≤ p)
    (hn : 0 < n) (hs : s ≤ n) (hs8 : n ≤ 8*s) :
    (s:ℝ)^(1-α) ≤ 8*(n:ℝ)^(2*p-1) := by
  have hs0 : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : (s:ℝ)^(2-α) ≤ (n:ℝ)^(2*p) :=
    (Real.rpow_le_rpow hs0.le (by exact_mod_cast hs) (sub_pos.mpr ha2).le).trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  rw [show 1-α = 2-α-1 by ring, Real.rpow_sub_one hs0.ne', Real.rpow_sub_one hn0.ne',
    ← mul_div_assoc]
  exact dm_ratio (by positivity) ht hs0 hn0 (by exact_mod_cast hs8)

theorem dm_translate {a : ℕ → ℕ} {p B K : ℝ} {n s : ℕ} (hp : 0 < p) (hK : 1 ≤ K)
    (hn : 0 < n) (hs : 4*s ≤ n) (hs8 : n ≤ 8*s)
    (hw : (n:ℝ)-4*s ≤ B*(n:ℝ)^p)
    (he : ∀ i : ℕ, 0 < i → i ≤ n → |err a i| ≤ K*(i:ℝ)^p) :
    |step a n| ≤ |step a (4*s)| + 32*B*K*(n:ℝ)^(2*p-1) := by
  have hinc (u v : ℕ) (h1 : s ≤ u) (h2 : u ≤ v) (h3 : v ≤ n)
      (h4 : v-u ≤ n-4*s) : |D a v - D a u| ≤ 8*B*K*(n:ℝ)^(2*p-1) := by
    refine dm_bound hp hK hn h2 h3 (by omega) ?_ he
    have ht : ((v-u : ℕ):ℝ) ≤ ((n-4*s : ℕ):ℝ) := by exact_mod_cast h4
    rw [Nat.cast_sub h2, Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] at ht
    exact ht.trans hw
  have h1 := abs_le.mp (hinc (4*s) n (by omega) hs le_rfl le_rfl)
  have h2 := abs_le.mp (hinc (2*s) (n/2) (by omega) (by omega) (by omega) (by omega))
  have h3 := abs_le.mp (hinc s (n/4) le_rfl (by omega) (by omega) (by omega))
  have h4 := abs_le.mp (le_refl |step a (4*s)|)
  rw [step, show 4*s/2 = 2*s by omega, show 4*s/4 = s by omega] at h4
  rw [step, step, show 4*s/2 = 2*s by omega, show 4*s/4 = s by omega]
  exact abs_le.mpr ⟨by linarith only [h1, h2, h3, h4], by linarith only [h1, h2, h3, h4]⟩

theorem dm_close {n s : ℕ} {p B : ℝ} (hn : 0 < n) (hw : (n:ℝ)-4*s ≤ B*(n:ℝ)^p)
    (h : 2*B ≤ (n:ℝ)^(1-p)) : n ≤ 8*s := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn0.le p)
  rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one] at ht
  exact_mod_cast (show (n:ℝ) ≤ 8*(s:ℝ) by linarith)

theorem approx {α ν p : ℝ} {a : ℕ → ℕ} (ha : 0 < α) (ha2 : α < 2)
    (hv : 0 < ν) (hv1 : ν ≤ 1) (hp : 0 < p) (hp1 : p < 1)
    (hvp : 1-ν ≤ p) (hap : 1-α/2 ≤ p) (hy : hyp α ν a) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ K : ℝ, 1 ≤ K →
      (∀ i : ℕ, 0 < i → i ≤ n → |err a i| ≤ K*(i:ℝ)^p) →
      |step a n| ≤ B*K*(n:ℝ)^(2*p-1) := by
  have _ := ha
  obtain ⟨B, hB, N, hN⟩ := mesh hv hv1 hp hp1 hvp
  obtain ⟨C, hC, hh⟩ := hy
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1-p)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (2*B)))
  refine ⟨8*C+32*B, by linarith, max (max M N) 1, ?_⟩
  intro n hn K hK he
  have hn0 : 0 < n := by omega
  obtain ⟨j, _, hj, _, hs, _, hw, _⟩ := hN n (by omega)
  have h8 := dm_close hn0 hw (hM n (by omega))
  have ht' := dm_translate hp hK hn0 hs h8 hw he
  have hh' : |step a (4*samp ν j)| ≤ C*(samp ν j:ℝ)^(1-α) := by
    rw [dm_sample]
    exact hh j hj
  have hs' := dm_samp_bound ha2 hap hn0 (by omega : samp ν j ≤ n) h8
  have hbase := hh'.trans (mul_le_mul_of_nonneg_left hs' hC.le)
  have hK' := mul_le_mul_of_nonneg_right hK (show 0 ≤ C * (8*(n:ℝ)^(2*p-1)) by positivity)
  linarith only [ht', hbase, hK']

lemma dw_near {p B : ℝ} (hp : 0 < p) (hp1 : p < 1) (hb : 1 ≤ B)
    {a n : ℕ} (ha : a ≤ 2*n) : B*(a:ℝ)^p ≤ 2*B*(n:ℝ)^p := by
  have ha' : (a:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast ha
  have hu := Real.rpow_le_rpow (by positivity) ha' hp.le
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hu
  have h2 : (2:ℝ)^p ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp1.le).trans_eq
      (Real.rpow_one 2)
  calc
    _ ≤ B*((2:ℝ)^p*(n:ℝ)^p) := mul_le_mul_of_nonneg_left hu (zero_le_one.trans hb)
    _ ≤ B*(2*(n:ℝ)^p) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 (by positivity)) (zero_le_one.trans hb)
    _ = _ := by ring

lemma dw_offsets (N n m : ℕ) (hn : 2*N ≤ n) (hm : 2*m < n) (sign : Bool) :
    ∃ a b : ℕ, N ≤ a ∧ a+m=b ∧ a ≤ n ∧ n ≤ b ∧ n ≤ 2*a ∧ b < 2*n ∧
      (sign=true → n ≤ a) ∧ (sign=false → b ≤ n) := by
  cases sign
  · exact ⟨n-m,n,by omega,by omega,by omega,le_rfl,by omega,by omega,
      fun h => by contradiction,fun _ => le_rfl⟩
  · exact ⟨n,n+m,by omega,rfl,le_rfl,by omega,by omega,by omega,
      fun _ => le_rfl,fun h => by contradiction⟩

theorem windows {ν p B R : ℝ} {N : ℕ} (hp : 0 < p) (hp1 : p < 1) (hb : 1 ≤ B)
    (hr : 16*B ≤ R)
    (mesh' : ∀ n : ℕ, N ≤ n → ∃ j k : ℕ, 0 < j ∧ 0 < k ∧
      4*samp ν j ≤ n ∧ n ≤ 4*samp ν k ∧ (n:ℝ)-4*samp ν j ≤ B*(n:ℝ)^p ∧
      4*(samp ν k:ℝ)-(n:ℝ) ≤ B*(n:ℝ)^p) :
    ∀ᶠ n : ℕ in atTop, ∀ sign : Bool, ∃ u v : ℕ,
      (∃ j : ℕ, 0 < j ∧ u = 4*samp ν j) ∧ (∃ j : ℕ, 0 < j ∧ v = 4*samp ν j) ∧
      n ≤ 2*u ∧ v < 2*n ∧ u ≤ v ∧ (sign=true → n ≤ u) ∧ (sign=false → v ≤ n) ∧
      R*(n:ℝ)^p ≤ (v:ℝ)-u ∧ (v:ℝ)-u ≤ 4*R*(n:ℝ)^p ∧
      (v:ℝ)-n ≤ 4*R*(n:ℝ)^p ∧ (n:ℝ)-u ≤ 4*R*(n:ℝ)^p := by
  have hR : 0 < R := by linarith only [hr,hb]
  have hlarge : ∀ᶠ n : ℕ in atTop, 4*R < (n:ℝ)^(1-p) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hp1)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (4*R))
  filter_upwards [eventually_ge_atTop (2*N),eventually_ge_atTop 1,hlarge] with n hn hn1 hg
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  let m := ⌊2*R*(n:ℝ)^p⌋₊
  have hmhi : (m:ℝ) ≤ 2*R*(n:ℝ)^p := Nat.floor_le (by positivity)
  have hmlo : 2*R*(n:ℝ)^p < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : 2*m < n := by
    have hx := mul_lt_mul_of_pos_right hg (Real.rpow_pos_of_pos hn0 p)
    rw [← Real.rpow_add hn0,sub_add_cancel,Real.rpow_one] at hx
    have h : 2*(m:ℝ) < (n:ℝ) := by linarith only [hx,hmhi]
    exact_mod_cast h
  intro sign
  obtain ⟨a,b,ha,hab,han,hnb,ha2,hb2,ht,hf⟩ := dw_offsets N n m hn hm sign
  obtain ⟨_,j,_,hj,_,haj,_,hju⟩ := mesh' a ha
  obtain ⟨k,_,hk,_,hkb,_,hvk,_⟩ := mesh' b (by omega)
  let u := 4*samp ν j
  let v := 4*samp ν k
  have hu : a ≤ u := haj
  have hv : v ≤ b := hkb
  have hua : (u:ℝ)-(a:ℝ) ≤ 2*B*(n:ℝ)^p := by
    unfold u
    push_cast
    exact hju.trans (dw_near hp hp1 hb (by omega))
  have hvb : (b:ℝ)-(v:ℝ) ≤ 2*B*(n:ℝ)^p := by
    unfold v
    push_cast
    exact hvk.trans (dw_near hp hp1 hb hb2.le)
  have hAB : (a:ℝ)+m = b := by exact_mod_cast hab
  have hw : R*(n:ℝ)^p ≤ (v:ℝ)-u := by
    have hB1 : 1 ≤ B*(n:ℝ)^p := one_le_mul_of_one_le_of_one_le hb
      (Real.one_le_rpow hn' hp.le)
    have hR16 := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hn0.le p)
    linarith only [hAB,hmlo,hua,hvb,hB1,hR16]
  have hw0 : 0 < R*(n:ℝ)^p := by positivity
  have huv : u ≤ v := by
    have h : (u:ℝ) ≤ v := by linarith only [hw,hw0]
    exact_mod_cast h
  refine ⟨u,v,⟨j,hj,rfl⟩,⟨k,hk,rfl⟩,by omega,by omega,huv,
    fun h => (ht h).trans hu,fun h => hv.trans (hf h),hw,?_⟩
  have hu' : (a:ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (v:ℝ) ≤ b := by exact_mod_cast hv
  have han' : (a:ℝ) ≤ n := by exact_mod_cast han
  have hnb' : (n:ℝ) ≤ b := by exact_mod_cast hnb
  refine ⟨?_,?_,?_⟩ <;> linarith only [hAB,hu',hv',han',hnb',hmhi,hw0]

end
end DyadicRec
