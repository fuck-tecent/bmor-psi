import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.LargeDRegime

/-! Project the small exclusive factors to divisors of the two source moduli, then strip the
long source variable before taking absolute values. All terms except the simultaneous congruence
count have a power saving under the uniform Mertens estimate. -/

open Finset

namespace GoldbachDenseDivisors

noncomputable section

theorem exclusive_small_iff {g u v : ℕ} (hg : g ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hc : u.Coprime v) : exclusive (g*u) (g*v) = exclusive (g*u) g := by
  have hset : (g*u).primeFactors.filter (fun p => ¬p^(g*u).factorization p ∣ g*v) =
      (g*u).primeFactors.filter (fun p => ¬p^(g*u).factorization p ∣ g) := by
    ext p
    simp only [mem_filter]
    refine and_congr_right fun hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    rw [hprime.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hg hv),
      hprime.pow_dvd_iff_le_factorization hg, Nat.factorization_mul hg hu,
      Nat.factorization_mul hg hv, Finsupp.add_apply, Finsupp.add_apply]
    by_cases hpu : p ∣ u
    · have hpv : ¬p ∣ v := fun h =>
        hprime.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpu h)
      rw [Nat.factorization_eq_zero_of_not_dvd hpv, add_zero]
    · rw [Nat.factorization_eq_zero_of_not_dvd hpu, add_zero]
      omega
  unfold exclusive
  rw [hset]

theorem F_BB_zero_of_large_R {N a q t D k l R Y : ℕ} (I : Finset ℕ)
    (hk : 0 < k) (hl : 0 < l)
    (hR : k.gcd l * ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊^2 * Y ≤ R) :
    F_BB N a q t D k l R Y I = 0 := by
  let g := k.gcd l
  let B := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
  unfold F_BB
  apply div_eq_zero_iff.mpr (Or.inl ?_)
  apply sum_eq_zero
  intro b _
  apply sum_eq_zero
  intro d₁ hd₁
  obtain ⟨hd₁,he₁⟩ := mem_filter.mp hd₁
  have hs₁ : d₁ ≤ B := (Nat.le_of_dvd (exclusive_pos _ _)
    (dvd_exclusive_of_dvd_div_gcd hk hl (Nat.dvd_of_mem_divisors hd₁))).trans he₁
  apply sum_eq_zero
  intro d₂ hd₂
  obtain ⟨hd₂,he₂,_,hrt⟩ := mem_filter.mp hd₂
  have hdv : d₂ ∣ l / l.gcd k := by simpa only [Nat.gcd_comm l k] using Nat.dvd_of_mem_divisors hd₂
  have hle := Nat.le_of_dvd (exclusive_pos _ _) (dvd_exclusive_of_dvd_div_gcd hl hk hdv)
  rw [Nat.gcd_comm l k] at hle
  have hs₂ : d₂ ≤ B := hle.trans he₂
  exfalso
  apply (not_lt_of_ge hR) (hrt.trans_le ?_)
  exact Nat.mul_le_mul_right Y (Nat.mul_le_mul_left g (by
    simpa only [sq] using Nat.mul_le_mul hs₁ hs₂))

theorem F_BA_zero_of_lt {N a q t D k l R Y : ℕ} (I : Finset ℕ) (hRl : R < l) :
    F_BA N a q t D k l R Y I = 0 := by
  unfold F_BA
  apply div_eq_zero_iff.mpr (Or.inl ?_)
  rw [neg_eq_zero]
  apply sum_eq_zero
  intro b _
  apply sum_eq_zero
  intro d hd
  obtain ⟨hdd,_,hle,_⟩ := mem_filter.mp hd
  have hdl : l ≤ d*l := Nat.le_mul_of_pos_left l (Nat.pos_of_mem_divisors hdd)
  omega

theorem F_AB_zero_of_lt {N a q t D k l R Y : ℕ} (I : Finset ℕ) (hRk : R < k) :
    F_AB N a q t D k l R Y I = 0 := by
  unfold F_AB
  apply div_eq_zero_iff.mpr (Or.inl ?_)
  rw [neg_eq_zero]
  apply sum_eq_zero
  intro b _
  apply sum_eq_zero
  intro d hd
  obtain ⟨hdd,_,hle,_⟩ := mem_filter.mp hd
  have hdk : k ≤ d*k := Nat.le_mul_of_pos_left k (Nat.pos_of_mem_divisors hdd)
  omega

theorem count_eq_simultaneous {N a q t D k l R Y : ℕ} (I : Finset ℕ)
    (hk : 0 < k) (hl : 0 < l) (hkq : k.Coprime (a*q)) (hlt : l.Coprime (a*t))
    (hgap : k.gcd l ∣ max q t - min q t) :
    F_AA_count N a q t D k l R Y I =
      if k.lcm l ≤ R ∧ R < k.lcm l * Y then
        (((I.filter (fun r => r.Coprime D ∧ (a*q*r) % k = N % k ∧
          (a*t*r) % l = N % l)).card : ℕ) : ℝ)
      else 0 := by
  unfold F_AA_count
  split_ifs with h
  · obtain ⟨b,hb,hroots⟩ := crtRoots_eq_singleton hk hl hkq hlt hgap
    obtain ⟨_,hbk,hbl⟩ := mem_filter.mp hb
    rw [hroots, sum_singleton]
    congr 2
    ext r
    simp only [mem_filter, and_congr_right_iff]
    intro _ _
    change (r ≡ b [MOD k.lcm l]) ↔
      a*q*r ≡ N [MOD k] ∧ a*t*r ≡ N [MOD l]
    constructor
    · intro hr
      exact ⟨((hr.of_dvd (Nat.dvd_lcm_left _ _)).mul_left (a*q)).trans hbk,
        ((hr.of_dvd (Nat.dvd_lcm_right _ _)).mul_left (a*t)).trans hbl⟩
    · rintro ⟨hrk,hrl⟩
      exact Nat.mod_lcm (Nat.ModEq.cancel_left_of_coprime hkq (hrk.trans (Nat.ModEq.symm hbk)))
        (Nat.ModEq.cancel_left_of_coprime hlt (hrl.trans (Nat.ModEq.symm hbl)))
  · rfl

theorem small_R_collapse {N a q t D k l R : ℕ} (I : Finset ℕ)
    (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hkK : ⌊(N : ℝ)^(1/250 : ℝ)⌋₊ < k) (hlK : ⌊(N : ℝ)^(1/250 : ℝ)⌋₊ < l)
    (hg : k.gcd l ≤ ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊)
    (hR : R ≤ ⌊(N : ℝ)^(1/250 : ℝ)⌋₊) :
    let Y := ⌊(N : ℝ)^(1/100000 : ℝ)⌋₊
    F_dense N a q t D k l R I = F_small_d N a q t D k l R Y I + F_BB N a q t D k l R Y I := by
  intro Y
  have hRl := hR.trans_lt hlK
  have hRk := hR.trans_lt hkK
  have hs : ¬ k.lcm l ≤ R := by
    have hk : 0 < k := by omega
    have hl : 0 < l := by omega
    have hle := Nat.le_of_dvd (Nat.lcm_pos hk hl) (Nat.dvd_lcm_left k l)
    omega
  rw [F_dense_eq_small_add_large (Y := Y), F_large_d_eq_four_parts N a q t D k l R I hN hD hkK hlK hg]
  simp only [F_BA_zero_of_lt I hRl, F_AB_zero_of_lt I hRk, F_AA_count, F_AA_dens,
    hs, false_and, ite_false, sub_self, add_zero, Y]

def totalForm (N a h U V W M J K R G G₀ H : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → Finset ℕ → ℝ) : ℝ :=
  let Q := (Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
    q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
  let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
  ∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)),
    ∑ v ∈ VQ q, ∑ z ∈ VQ t,
      let I := (Ico R (2*R)).filter (fun r : ℕ =>
        M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
      ∑ x ∈ (S_fn N a q J).filter (fun x => K < prodNat x),
        ∑ y ∈ (S_fn N a t J).filter (fun y =>
          K < prodNat y ∧ R ≤ G * (prodNat x).lcm (prodNat y) ∧
          (prodNat x).gcd (prodNat y) ≤ G₀ ∧ (prodNat x).gcd (prodNat y) ∣ max q t - min q t),
          A_fn N h U q v * A_fn N h U t z * w_fn x * w_fn y * F q t (prodNat x) (prodNat y) I

theorem totalForm_congr (N a h U V W M J K R G G₀ H : ℕ)
    {F F' : ℕ → ℕ → ℕ → ℕ → Finset ℕ → ℝ}
    (hF : ∀ q t k l I, K < k → K < l → k.gcd l ≤ G₀ → F q t k l I = F' q t k l I) :
    totalForm N a h U V W M J K R G G₀ H F = totalForm N a h U V W M J K R G G₀ H F' := by
  unfold totalForm
  refine sum_congr rfl fun q _ => sum_congr rfl fun t _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun z _ => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  obtain ⟨_,hl,_,hg,_⟩ := mem_filter.mp hy
  rw [hF _ _ _ _ _ (mem_filter.mp hx).2 hl hg]

private lemma power_to_log52 {X : ℝ} (hX : 1 < X) :
    X^(-(1/200000 : ℝ)) ≤ (10400000 : ℝ)^52/(Real.log X)^52 := by
  have hp := log_le_inv_mul_rpow (1/10400000) (by norm_num) hX.le
  norm_num only [one_div_div, div_one] at hp
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hXp : 0 < X := lt_trans zero_lt_one hX
  rw [Real.rpow_neg hXp.le, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hpow := pow_le_pow_left₀ hlog.le hp 52
  rw [mul_pow, ← Real.rpow_natCast (X^(1/10400000 : ℝ)), ← Real.rpow_mul hXp.le] at hpow
  convert hpow using 1; norm_num

/-- In the range between the two exceptional supports the full dense kernel is the small-divisor
kernel, so the logarithmic estimate is unconditional and includes all outer weights. -/
theorem intervening_range_total_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
      let K := ⌊(N : ℝ)^(1/250 : ℝ)⌋₊
      let G := ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊
      let G₀ := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(1/10 : ℝ)⌋₊
      let B := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
      let Y := ⌊(N : ℝ)^(1/100000 : ℝ)⌋₊
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 → L^70 ≤ (V : ℝ) → V ≤ W →
        (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) → 1 ≤ R → (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        G₀*B^2*Y ≤ R → R ≤ K →
        |totalForm N a h U V W M J K R G G₀ H (fun q t k l I =>
          F_dense N a q t (h*N) k l R I)| ≤ C * (N : ℝ)^2 / ((R : ℝ)*L^52) := by
  obtain ⟨C,hC,hsmall⟩ := small_d_total_bound
  refine ⟨C*(10400000 : ℝ)^52, by positivity, ?_⟩
  intro N hN L U M J K G G₀ H B Y a h V W R ha hh hha hcop haL hhL hV hVW hW hR hRN hlow hupp
  have hN1 : 1 ≤ N := by omega
  have hchange : totalForm N a h U V W M J K R G G₀ H (fun q t k l I =>
      F_dense N a q t (h*N) k l R I) = totalForm N a h U V W M J K R G G₀ H (fun q t k l I =>
      F_small_d N a q t (h*N) k l R Y I) := by
    apply totalForm_congr
    intro q t k l I hk hl hg
    have h := small_R_collapse (N := N) (a := a) (q := q) (t := t) I
      hN1 (Nat.mul_pos hh hN1) hk hl hg hupp
    have hcut : (k.gcd l)*B^2*Y ≤ R :=
      (Nat.mul_le_mul_right Y (Nat.mul_le_mul_right (B^2) hg)).trans hlow
    rw [h, F_BB_zero_of_large_R I (by omega) (by omega) hcut, add_zero]
  rw [hchange]
  have hs := hsmall N hN a h V W R ha hh hha hcop haL hhL hV hVW hW hR hRN
  apply hs.trans
  have hh' := power_to_log52 (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  calc
    _ ≤ C*((N : ℝ)^2/(R : ℝ))*((10400000 : ℝ)^52 / L^52) :=
      mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = _ := by ring

def projectedDisc (N a q t D g i j : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ b ∈ crtRoots N a q t (g*i) (g*j), discTerm D g (i*j) b I

theorem project_discrepancy {N a q t D k l i j : ℕ} (I : Finset ℕ)
    (hk : 0 < k) (hl : 0 < l) (hkq : k.Coprime (a*q)) (hlt : l.Coprime (a*t))
    (hgap : k.gcd l ∣ max q t - min q t)
    (hi : i ∣ k/k.gcd l) (hj : j ∣ l/k.gcd l) :
    (∑ b ∈ crtRoots N a q t k l, discTerm D (k.gcd l) (i*j) b I) =
      projectedDisc N a q t D (k.gcd l) i j I := by
  let g := k.gcd l
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hgk : g ∣ k := Nat.gcd_dvd_left k l
  have hgl : g ∣ l := Nat.gcd_dvd_right k l
  have hgi : g*i ∣ k := (Nat.dvd_div_iff_mul_dvd hgk).mp hi
  have hgj : g*j ∣ l := (Nat.dvd_div_iff_mul_dvd hgl).mp hj
  have hi' := Nat.pos_of_dvd_of_pos hgi hk
  have hj' := Nat.pos_of_dvd_of_pos hgj hl
  have hij := ((coprime_div_gcd k l hk).coprime_dvd_left hi).coprime_dvd_right hj
  have hgg : (g*i).gcd (g*j) = g := by rw [Nat.gcd_mul_left, hij.gcd_eq_one, Nat.mul_one]
  obtain ⟨b,hb,hr⟩ := crtRoots_eq_singleton (N := N) hk hl hkq hlt hgap
  obtain ⟨c,hc,hr'⟩ := crtRoots_eq_singleton (N := N) hi' hj' (hkq.coprime_dvd_left hgi)
    (hlt.coprime_dvd_left hgj) (by rw [hgg]; exact hgap)
  unfold projectedDisc
  rw [hr, hr', sum_singleton, sum_singleton]
  obtain ⟨_,hbk,hbl⟩ := mem_filter.mp hb
  obtain ⟨_,hci,hcj⟩ := mem_filter.mp hc
  have hbi := (Nat.ModEq.of_dvd hgi hbk).trans (Nat.ModEq.symm hci)
  have hbj := (Nat.ModEq.of_dvd hgj hbl).trans (Nat.ModEq.symm hcj)
  have hbc := Nat.mod_lcm (Nat.ModEq.cancel_left_of_coprime (hkq.coprime_dvd_left hgi) hbi)
    (Nat.ModEq.cancel_left_of_coprime (hlt.coprime_dvd_left hgj) hbj)
  have hs : (g*i).lcm (g*j) = g*(i*j) := by
    rw [lcm_of_gcd_eq hgg, Nat.mul_div_cancel_left j hg, Nat.mul_assoc]
  rw [hs] at hbc
  unfold discTerm
  rw [show b % (k.gcd l * (i*j)) = c % (k.gcd l * (i*j)) from hbc]

def stripSource (N a q J K l g m lo hi : ℕ) : ℝ :=
  ∑ x ∈ (S_fn N a q J).filter (fun x =>
    K < prodNat x ∧ lo < prodNat x ∧ prodNat x ≤ hi ∧ (prodNat x).gcd l = g ∧ g*m ∣ prodNat x),
    w_fn x / (prodNat x : ℝ)

theorem divisor_rectangle {k g S T : ℕ} (hk : k ≠ 0) (hg : g ∣ k)
    (P : ℕ → Prop) (Q : ℕ → ℕ → Prop) [DecidablePred P] [∀ i, DecidablePred (Q i)]
    (f : ℕ → ℕ → ℝ)
    (hT : ∀ i ∈ (k/g).divisors, P i → i ≤ T)
    (hS : ∀ i ∈ (k/g).divisors, P i → ∀ e ∈ ((k/g)/i).divisors, Q i e → i*e ≤ S) :
    (∑ i ∈ (k/g).divisors.filter P, ∑ e ∈ ((k/g)/i).divisors.filter (Q i), f i e) =
      ∑ i ∈ Icc 1 T, ∑ e ∈ (Icc 1 (S/i)).filter (fun e => g*(i*e) ∣ k ∧ P i ∧ Q i e), f i e := by
  have hkg : 0 < k/g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hg)
    (Nat.pos_of_dvd_of_pos hg (Nat.pos_of_ne_zero hk))
  rw [sum_sigma', sum_sigma']
  congr 1
  ext ⟨i,e⟩
  simp only [mem_sigma, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hi,hp⟩,he,hq⟩
    have hid := Nat.dvd_of_mem_divisors hi
    have hed := Nat.dvd_of_mem_divisors he
    have hie := (Nat.dvd_div_iff_mul_dvd hid).mp hed
    refine ⟨⟨Nat.pos_of_mem_divisors hi,hT i hi hp⟩,
      ⟨Nat.pos_of_mem_divisors he,(Nat.le_div_iff_mul_le (Nat.pos_of_mem_divisors hi)).mpr ?_⟩,
      (Nat.dvd_div_iff_mul_dvd hg).mp hie,hp,hq⟩
    simpa only [Nat.mul_comm e i] using hS i hi hp e he hq
  · rintro ⟨⟨hip,_⟩,_,hd,hp,hq⟩
    have hie := (Nat.dvd_div_iff_mul_dvd hg).mpr hd
    have hi := (dvd_mul_right i e).trans hie
    have he := (Nat.dvd_div_iff_mul_dvd hi).mpr hie
    exact ⟨⟨Nat.mem_divisors.mpr ⟨hi,hkg.ne'⟩,hp⟩,Nat.mem_divisors.mpr
      ⟨he,(Nat.div_pos (Nat.le_of_dvd hkg hi) hip).ne'⟩,hq⟩

theorem rectangle_strip_swap (N a q J K l g S T lo hi : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ x ∈ (sourcePairs N a q J K).filter (fun x =>
        lo < prodNat x ∧ prodNat x ≤ hi ∧ (prodNat x).gcd l = g),
      (w_fn x / (prodNat x : ℝ)) * ∑ i ∈ Icc 1 T, ∑ e ∈ (Icc 1 (S/i)).filter
        (fun e => g*(i*e) ∣ prodNat x), (i : ℝ)*f i e) =
      ∑ i ∈ Icc 1 T, ∑ e ∈ Icc 1 (S/i), (i : ℝ)*f i e * stripSource N a q J K l g (i*e) lo hi := by
  classical
  let X := (sourcePairs N a q J K).filter (fun x =>
      lo < prodNat x ∧ prodNat x ≤ hi ∧ (prodNat x).gcd l = g)
  change (∑ x ∈ X, _ * ∑ i ∈ _, ∑ e ∈ _, _) = _
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have hV : ((S_fn N a q J).filter (fun x =>
      K < prodNat x ∧ lo < prodNat x ∧ prodNat x ≤ hi ∧ (prodNat x).gcd l = g ∧
      g*(i*e) ∣ prodNat x)) = X.filter (fun x => g*(i*e) ∣ prodNat x) := by
    ext x; simp only [X, sourcePairs, mem_filter]; tauto
  conv_rhs => rw [stripSource, hV, mul_sum, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

def clippedDisc (N a q t D g i j : ℕ) (I : Finset ℕ) : ℝ :=
  let z := projectedDisc N a q t D g i j I
  if |z| ≤ (D.divisors.card : ℝ) then z else 0

lemma abs_clippedDisc (N a q t D g i j : ℕ) (I : Finset ℕ) :
    |clippedDisc N a q t D g i j I| ≤ (D.divisors.card : ℝ) := by
  dsimp only [clippedDisc]
  split_ifs with h
  · exact h
  · rw [abs_zero]; positivity

lemma clippedDisc_of_root {N a q t D k l i j b L U : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hD : 0 < D) (hkq : k.Coprime (a*q)) (hlt : l.Coprime (a*t))
    (hkD : k.Coprime D) (hlD : l.Coprime D) (hgap : k.gcd l ∣ max q t - min q t)
    (hi : i ∣ k/k.gcd l) (hj : j ∣ l/k.gcd l) (hroot : crtRoots N a q t k l = {b}) :
    clippedDisc N a q t D (k.gcd l) i j (Ico L U) = discTerm D (k.gcd l) (i*j) b (Ico L U) := by
  let g := k.gcd l
  have hg := Nat.gcd_pos_of_pos_left l hk
  have hgi : g*i ∣ k := (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left k l)).mp hi
  have hjl : j ∣ l := hj.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k l))
  have hgi' := Nat.pos_of_dvd_of_pos hgi hk
  have hj' := Nat.pos_of_dvd_of_pos hjl hl
  have hco : (g*(i*j)).Coprime D := by
    rw [← Nat.mul_assoc]
    exact (hkD.coprime_dvd_left hgi).mul_left (hlD.coprime_dvd_left hjl)
  have h := project_discrepancy (N := N) (D := D) (Ico L U) hk hl hkq hlt hgap hi hj
  rw [hroot, sum_singleton] at h
  have hbound := abs_coprime_mod_discrepancy_Ico_le L U D (g*(i*j)) b hD
    (Nat.mul_assoc g i j ▸ Nat.mul_pos hgi' hj') hco
  unfold clippedDisc
  rw [← h, ite_eq_left]
  simpa only [discTerm, Nat.cast_mul, mul_assoc] using hbound

def baRowCoef (N a q t D g l R Y : ℕ) (I : Finset ℕ) (i e : ℕ) : ℝ :=
  let S := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
  if (exclusive (g*i) l ≤ S ∧ i*l ≤ R ∧ R < i*l*Y) ∧ exclusive (g*(i*e)) l ≤ S
  then (ArithmeticFunction.moebius e : ℝ) * clippedDisc N a q t D g i (l/g) I else 0

lemma abs_baRowCoef (N a q t D g l R Y : ℕ) (I : Finset ℕ) (i e : ℕ) :
    |baRowCoef N a q t D g l R Y I i e| ≤ (D.divisors.card : ℝ) := by
  dsimp only [baRowCoef]
  split_ifs
  · rw [abs_mul]
    exact (mul_le_mul (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e))
      (abs_clippedDisc ..) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [abs_zero]; positivity

theorem BA_rectangle {N a q t D k l R Y L U : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hD : 0 < D) (hkq : k.Coprime (a*q)) (hlt : l.Coprime (a*t))
    (hkD : k.Coprime D) (hlD : l.Coprime D) (hgap : k.gcd l ∣ max q t - min q t) :
    let g := k.gcd l
    let S := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
    F_BA N a q t D k l R Y (Ico L U) =
      -((g : ℝ)/(k : ℝ)) * ∑ i ∈ Icc 1 (R/l), ∑ e ∈ (Icc 1 (S/i)).filter
        (fun e => g*(i*e) ∣ k), (i : ℝ)*baRowCoef N a q t D g l R Y (Ico L U) i e := by
  intro g S
  let P := fun i => exclusive (g*i) l ≤ S ∧ i*l ≤ R ∧ R < i*l*Y
  let Q := fun i e => exclusive (g*(i*e)) l ≤ S
  let f := fun i e : ℕ => (i : ℝ)*(ArithmeticFunction.moebius e : ℝ)*
    clippedDisc N a q t D g i (l/g) (Ico L U)
  obtain ⟨b,_,hroot⟩ := crtRoots_eq_singleton (N := N) hk hl hkq hlt hgap
  have hrect := divisor_rectangle (k := k) (g := g) (S := S) (T := R/l)
    hk.ne' (Nat.gcd_dvd_left _ _) P Q f
    (fun i _ hp => (Nat.le_div_iff_mul_le hl).mpr hp.2.1)
    (fun i hi _ e he hec => Nat.le_of_dvd (exclusive_pos _ _) (dvd_exclusive_of_dvd_div_gcd
      hk hl ((Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hi)).mp
        (Nat.dvd_of_mem_divisors he))) |>.trans hec)
  have hcoef : (∑ i ∈ Icc 1 (R/l), ∑ e ∈ (Icc 1 (S/i)).filter
        (fun e => g*(i*e) ∣ k ∧ P i ∧ Q i e), f i e) =
      ∑ i ∈ Icc 1 (R/l), ∑ e ∈ (Icc 1 (S/i)).filter (fun e => g*(i*e) ∣ k),
        (i : ℝ)*baRowCoef N a q t D g l R Y (Ico L U) i e := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    change (if g*(i*e) ∣ k ∧ P i ∧ Q i e then f i e else 0) =
      if g*(i*e) ∣ k then (i : ℝ)*(if P i ∧ Q i e then _ else 0) else 0
    by_cases hd : g*(i*e) ∣ k <;> by_cases hp : P i ∧ Q i e <;>
      simp only [hd, hp, and_true, and_false, ite_true, ite_false, mul_zero,
        f, mul_assoc]
  rw [← hcoef, ← hrect, F_BA, hroot, sum_singleton]
  have hsum : (∑ i ∈ (k/g).divisors.filter P, ∑ e ∈ ((k/g)/i).divisors.filter (Q i),
        ((g*i : ℕ) : ℝ)*(ArithmeticFunction.moebius e : ℝ)*discTerm D g (i*(l/g)) b (Ico L U)) =
      (g : ℝ) * ∑ i ∈ (k/g).divisors.filter P, ∑ e ∈ ((k/g)/i).divisors.filter (Q i), f i e := by
    simp_rw [mul_sum]
    refine sum_congr rfl fun i hi => sum_congr rfl fun e _ => ?_
    dsimp only [f]
    rw [clippedDisc_of_root hk hl hD hkq hlt hkD hlD hgap
      (Nat.dvd_of_mem_divisors (mem_filter.mp hi).1) dvd_rfl hroot, Nat.cast_mul]
    ring
  rw [hsum]
  ring

/-- Sum a stripped source row before taking absolute values. The length in the complementary
divisor costs a harmonic sum, rather than a full extra factor of the exclusive cutoff. -/
theorem strip_rectangle_bound {C B A : ℝ} (hC : 0 < C) (hB : 1 ≤ B) (hA : 0 ≤ A)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      C * (X : ℝ)^(4/5 : ℝ))
    (N a q J K l g S T : ℕ) (lo hi : ℕ → ℕ → ℕ) (f : ℕ → ℕ → ℝ)
    (hN : 3 ≤ N) (ha : 0 < a) (hq : 0 < q) (hJ : 0 < J)
    (hl : 0 < l) (hg : 0 < g) (hgl : g ∣ l)
    (hf : ∀ i ∈ Icc 1 T, ∀ e ∈ Icc 1 (S/i), |f i e| ≤ A)
    (hτ : ∀ m : ℕ, 1 ≤ m → m ≤ S → ((g*m).divisors.card : ℝ) ≤ B)
    (hτu : ∀ u : ℕ, 1 ≤ u → u ≤ g*S → ((u*(a*q*N)*(l/g)).divisors.card : ℝ) ≤ B) :
    |∑ i ∈ Icc 1 T, ∑ e ∈ Icc 1 (S/i), (i : ℝ) * f i e *
      stripSource N a q J K l g (i*e) (lo i e) (hi i e)| ≤
      (T : ℝ)*(1+Real.log (S : ℝ)) * A * (2*C*B^3*(3+Real.log (N : ℝ))^3) *
        (((g*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ)/(g : ℝ) := by
  classical
  let P := 2*C*B^3*(3+Real.log (N : ℝ))^3
  let Z := A*P*((((g*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ))/(g : ℝ)
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hterm (i : ℕ) (hiT : i ∈ Icc 1 T) (e : ℕ) (he : e ∈ Icc 1 (S/i)) :
      |(i : ℝ)*f i e*stripSource N a q J K l g (i*e) (lo i e) (hi i e)| ≤
        Z * (1/(e : ℝ)) := by
    have hip := (mem_Icc.mp hiT).1
    obtain ⟨hep,hes⟩ := mem_Icc.mp he
    have hie : i*e ≤ S := by simpa only [Nat.mul_comm e i] using (Nat.le_div_iff_mul_le hip).mp hes
    have hip' : (i : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hip
    have hgp' : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    have he' : (e : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hep
    have h := x_sum_strip_Ioc_bound hC hm N a q J K l g (i*e) (lo i e) (hi i e) B
      hN ha hq hJ hl hg hgl (Nat.mul_pos hip hep) hB (hτ _ (Nat.mul_pos hip hep) hie)
      (fun u hu hu' => hτu u hu (hu'.trans (Nat.mul_le_mul_left g hie)))
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (hf i hiT e he) (Nat.cast_nonneg _))
      h (abs_nonneg _) (by positivity)).trans
    change (i : ℝ)*A * (P * _ / (((g*(i*e) : ℕ) : ℝ))) ≤ _
    have hmono : ((((g*(i*e) : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ)) ≤
        ((((g*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ)) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left g hie) (Nat.cast_nonneg _)
    calc
      _ ≤ (i : ℝ)*A * (P * ((((g*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ)) / (((g*(i*e) : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmono hP) (by positivity)) (by positivity)
      _ = _ := by dsimp only [Z]; push_cast; field_simp [hip',hgp',he']
  have hrow (i : ℕ) (hiT : i ∈ Icc 1 T) :
      |∑ e ∈ Icc 1 (S/i), (i : ℝ)*f i e*stripSource N a q J K l g (i*e) (lo i e) (hi i e)| ≤
      Z*(1+Real.log (S : ℝ)) := by
    apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (hterm i hiT)).trans ?_)
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hZ
    exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self S i))
      (fun _ _ _ => by positivity)).trans (harmonic_sum_le S)
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hrow).trans ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  apply le_of_eq
  dsimp only [Z,P]
  ring

theorem BA_fixed_g {C B : ℝ} (hC : 0 < C) (hB : 1 ≤ B)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      C*(X : ℝ)^(4/5 : ℝ))
    (N a q t J K D l l' g R G Y L U : ℕ)
    (hN : 3 ≤ N) (ha : 0 < a) (hq : 0 < q) (hJ : 0 < J)
    (hD : 0 < D) (hl : 0 < l) (hg : 0 < g) (hgl : g ∣ l)
    (hl' : 0 < l') (hgl' : g ∣ l') (hl'l : l' ∣ l)
    (hR : 0 < R) (hG : 0 < G) (hlt : l'.Coprime (a*t)) (hlD : l'.Coprime D)
    (hgap : g ∣ max q t - min q t)
    (hXD : ∀ x ∈ sourcePairs N a q J K, (prodNat x).Coprime D)
    (hτ : ∀ m : ℕ, 1 ≤ m → m ≤ ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ → ((g*m).divisors.card : ℝ) ≤ B)
    (hτu : ∀ u : ℕ, 1 ≤ u → u ≤ g*⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ →
      ((u*(a*q*N)*(l/g)).divisors.card : ℝ) ≤ B) :
    let S := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
    |∑ x ∈ (sourcePairs N a q J K).filter (fun x =>
        R ≤ G * (prodNat x).lcm l ∧ (prodNat x).gcd l = g),
      w_fn x * F_BA N a q t D (prodNat x) l' R Y (Ico L U)| ≤
      ((R/l' : ℕ) : ℝ)*(1+Real.log (S : ℝ))*(D.divisors.card : ℝ)*
        (2*C*B^3*(3+Real.log (N : ℝ))^3)*((((g*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ)) := by
  intro S
  let lo := (R-1)/(G*(l/g))
  let f := baRowCoef N a q t D g l' R Y (Ico L U)
  let X := (sourcePairs N a q J K).filter (fun x =>
      lo < prodNat x ∧ prodNat x ≤ N ∧ (prodNat x).gcd l = g)
  have hlo {k : ℕ} (hkl : k.gcd l = g) : R ≤ G*k.lcm l ↔ lo < k := by
    dsimp only [lo]
    rw [lcm_of_gcd_eq hkl, Nat.div_lt_iff_lt_mul (Nat.mul_pos hG
      (Nat.div_pos (Nat.le_of_dvd hl hgl) hg)), show G*(k*(l/g)) = k*(G*(l/g)) by ring]
    omega
  have hxset : (sourcePairs N a q J K).filter (fun x =>
      R ≤ G*(prodNat x).lcm l ∧ (prodNat x).gcd l = g) = X := by
    ext x; simp only [X, mem_filter]
    constructor
    · rintro ⟨hx,hr,hg'⟩
      exact ⟨hx,(hlo hg').mp hr,(prod_source hx).2.1,hg'⟩
    · rintro ⟨hx,hr,_,hg'⟩
      exact ⟨hx,(hlo hg').mpr hr,hg'⟩
  have heq : (∑ x ∈ X, w_fn x * F_BA N a q t D (prodNat x) l' R Y (Ico L U)) =
      -(g : ℝ) * ∑ i ∈ Icc 1 (R/l'), ∑ e ∈ Icc 1 (S/i),
        (i : ℝ)*f i e * stripSource N a q J K l g (i*e) lo N := by
    rw [← rectangle_strip_swap]
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx',_,_,hgg⟩ := mem_filter.mp hx
    obtain ⟨hk,_,hkq⟩ := prod_source hx'
    have hgg' : (prodNat x).gcd l' = g := Nat.dvd_antisymm
      (hgg ▸ Nat.dvd_gcd (Nat.gcd_dvd_left (prodNat x) l') ((Nat.gcd_dvd_right _ _).trans hl'l))
      (Nat.dvd_gcd (hgg ▸ Nat.gcd_dvd_left _ _) hgl')
    have h := BA_rectangle (N := N) (R := R) (Y := Y) (L := L) (U := U)
      hk hl' hD hkq hlt (hXD x hx') hlD (hgg' ▸ hgap)
    dsimp only at h
    rw [hgg'] at h
    rw [h]
    dsimp only [S,f]
    ring
  rw [hxset, heq, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have h := strip_rectangle_bound hC hB (Nat.cast_nonneg D.divisors.card) hm
    N a q J K l g S (R/l') (fun _ _ => lo) (fun _ _ => N) f hN ha hq hJ hl hg hgl
    (fun _ _ _ _ => abs_baRowCoef ..) hτ hτu
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g)).trans_eq
  rw [mul_div_cancel₀ _ (show (g : ℝ) ≠ 0 by exact_mod_cast hg.ne')]

theorem AB_eq_BA_swap (N a q t D k l R Y : ℕ) (I : Finset ℕ) :
    F_AB N a q t D k l R Y I = F_BA N a t q D l k R Y I := by
  have hr : crtRoots N a q t k l = crtRoots N a t q l k := by
    ext b; simp only [crtRoots, mem_filter, Nat.lcm_comm l k, and_comm]
  unfold F_AB F_BA
  dsimp only
  rw [hr, Nat.gcd_comm l k]
  congr 2
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  rw [Nat.mul_comm (k / k.gcd l) d]

theorem sum_by_source_gcd {N a q J K l R G G₀ gap : ℕ} (hl : 0 < l)
    (f : ℕ × ℕ → ℝ) :
    (∑ x ∈ (sourcePairs N a q J K).filter (fun x => pairOK R G G₀ gap (prodNat x) l), f x) =
      ∑ g ∈ l.divisors.filter (fun g => g ≤ G₀ ∧ g ∣ gap),
        ∑ x ∈ (sourcePairs N a q J K).filter (fun x =>
          R ≤ G * (prodNat x).lcm l ∧ (prodNat x).gcd l = g), f x := by
  classical
  let T := l.divisors.filter (fun g => g ≤ G₀ ∧ g ∣ gap)
  change _ = ∑ g ∈ T, _
  simp_rw [sum_filter (s := sourcePairs N a q J K)]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  let g := (prodNat x).gcd l
  have hg : g ∈ l.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hl.ne'⟩
  by_cases hgT : g ∈ T
  · rw [sum_eq_single_of_mem g hgT (fun d _ hd => ite_eq_right (fun z => hd z.2.symm))]
    have ht := (mem_filter.mp hgT).2
    by_cases hr : R ≤ G * (prodNat x).lcm l
    · rw [ite_eq_left (show pairOK R G G₀ gap (prodNat x) l from ⟨hr,ht⟩), ite_eq_left ⟨hr,rfl⟩]
    · rw [ite_eq_right (fun z => hr z.1), ite_eq_right (fun z => hr z.1)]
  · have hn : ¬ pairOK R G G₀ gap (prodNat x) l :=
      fun z => hgT (mem_filter.mpr ⟨hg,z.2⟩)
    rw [ite_eq_right hn]
    symm
    apply sum_eq_zero
    intro d hd
    apply ite_eq_right
    rintro ⟨_,rfl⟩
    exact hgT hd

theorem BA_row_bound {C B : ℝ} (hC : 0 < C) (hB : 1 ≤ B)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      C*(X : ℝ)^(4/5 : ℝ))
    (N a q t J K D l R G G₀ Y L U : ℕ)
    (hN : 3 ≤ N) (ha : 0 < a) (hq : 0 < q) (hJ : 0 < J)
    (hD : 0 < D) (hl : 0 < l) (hR : 0 < R) (hG : 0 < G)
    (hlt : l.Coprime (a*t)) (hlD : l.Coprime D)
    (hXD : ∀ x ∈ sourcePairs N a q J K, (prodNat x).Coprime D)
    (hτl : (l.divisors.card : ℝ) ≤ B)
    (hτ : ∀ g ∈ l.divisors, ∀ m : ℕ, 1 ≤ m → m ≤ ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ →
      ((g*m).divisors.card : ℝ) ≤ B)
    (hτu : ∀ g ∈ l.divisors, ∀ u : ℕ, 1 ≤ u → u ≤ g*⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ →
      ((u*(a*q*N)*(l/g)).divisors.card : ℝ) ≤ B) :
    let S := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
    |∑ x ∈ (sourcePairs N a q J K).filter (fun x =>
      pairOK R G G₀ (max q t - min q t) (prodNat x) l),
      w_fn x * F_BA N a q t D (prodNat x) l R Y (Ico L U)| ≤
      (R : ℝ) * (B*(1+Real.log (S : ℝ))*(D.divisors.card : ℝ)*
        (2*C*B^3*(3+Real.log (N : ℝ))^3)*((((G₀*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ))) / (l : ℝ) := by
  intro S
  let T := l.divisors.filter (fun g => g ≤ G₀ ∧ g ∣ max q t - min q t)
  let W := (1+Real.log (S : ℝ))*(D.divisors.card : ℝ)*(2*C*B^3*(3+Real.log (N : ℝ))^3)
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have hS : 1 ≤ S := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
  have hlogS := Real.log_nonneg (show (1 : ℝ) ≤ S by exact_mod_cast hS)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let Z := ((R : ℝ)/(l : ℝ))*W*((((G₀*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ))
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  rw [sum_by_source_gcd hl]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (le_trans (b := ∑ _g ∈ T, Z) (sum_le_sum ?_) ?_)
  · intro g hg
    obtain ⟨hgd,hgg,hgap⟩ := mem_filter.mp hg
    have h := BA_fixed_g hC hB hm N a q t J K D l l g R G Y L U hN ha hq hJ hD hl
      (Nat.pos_of_mem_divisors hgd) (Nat.dvd_of_mem_divisors hgd) hl (Nat.dvd_of_mem_divisors hgd)
      dvd_rfl hR hG hlt hlD hgap hXD
      (hτ g hgd) (hτu g hgd)
    apply h.trans
    have hRl : ((R/l : ℕ) : ℝ) ≤ (R : ℝ)/(l : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hl)]
      exact_mod_cast Nat.div_mul_le_self R l
    dsimp only [Z]
    change _ ≤ (R : ℝ)/(l : ℝ)*W*_
    calc
      _ = ((R/l : ℕ) : ℝ)*W*((((g*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ)) := by dsimp only [W,S]; ring
      _ ≤ _ := by gcongr
  · rw [sum_const, nsmul_eq_mul]
    have ht : (T.card : ℝ) ≤ B :=
      (by exact_mod_cast card_filter_le l.divisors _ : (T.card : ℝ) ≤ (l.divisors.card : ℝ)).trans hτl
    exact (mul_le_mul_of_nonneg_right ht hZ).trans_eq (by dsimp only [Z,W]; ring)

private abbrev muR (e : ℕ) : ℝ := ArithmeticFunction.moebius e

private def smallExclusive (N g l i : ℕ) : Prop :=
  exclusive (g*i) l ≤ ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊

private instance (N g l i : ℕ) : Decidable (smallExclusive N g l i) := by
  unfold smallExclusive; infer_instance

private lemma smallExclusive_reduce {k l u : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hu : u ∣ k/k.gcd l) (N : ℕ) :
    smallExclusive N (k.gcd l) l u ↔ smallExclusive N (k.gcd l) (k.gcd l) u := by
  let g := k.gcd l
  have hg := Nat.gcd_pos_of_pos_left l hk
  have hkg := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left k l)) hg
  have hlg := Nat.div_pos (Nat.le_of_dvd hl (Nat.gcd_dvd_right k l)) hg
  have h := exclusive_small_iff hg.ne' (Nat.pos_of_dvd_of_pos hu hkg).ne' hlg.ne'
    ((coprime_div_gcd k l hk).coprime_dvd_left hu)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right k l)] at h
  unfold smallExclusive
  rw [h]

private def rightWeight (N g l j : ℕ) : ℝ :=
  if smallExclusive N g g j then
    ∑ e ∈ ((l/g)/j).divisors.filter (fun e => smallExclusive N g g (j*e)), muR e
  else 0

private def blockNumer (N D k _l g j R Y b : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ i ∈ (k/g).divisors.filter (fun i =>
      smallExclusive N g g i ∧ g*(i*j) ≤ R ∧ R < g*(i*j)*Y),
    ∑ e ∈ ((k/g)/i).divisors.filter (fun e => smallExclusive N g g (i*e)),
      (i : ℝ)*muR e*discTerm D g (i*j) b I

private lemma filter_swap (X T : Finset ℕ) (P : ℕ → Prop) (Q : ℕ → ℕ → Prop)
    [DecidablePred P] [∀ i, DecidablePred (Q i)] (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ X.filter P, ∑ j ∈ T.filter (Q i), f i j) =
      ∑ j ∈ T, ∑ i ∈ X.filter (fun i => P i ∧ Q i j), f i j := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : P i
  · simp only [hp,ite_true,true_and]
  · simp only [hp,ite_false,false_and,sum_const_zero]

private lemma BB_blockNumer {N a q t D k l R Y b : ℕ} (I : Finset ℕ)
    (hk : 0 < k) (hl : 0 < l) (hr : crtRoots N a q t k l = {b}) :
    let g := k.gcd l
    F_BB N a q t D k l R Y I = (∑ j ∈ (l/g).divisors,
      (j : ℝ)*rightWeight N g l j*blockNumer N D k l g j R Y b I) / ((k.lcm l/g : ℕ) : ℝ) := by
  intro g
  let P := smallExclusive N g l
  let Q := smallExclusive N g k
  let H := fun i j => g*(i*j) ≤ R ∧ R < g*(i*j)*Y
  unfold F_BB
  dsimp only
  rw [hr, sum_singleton]
  congr 1
  change (∑ i ∈ (k/g).divisors.filter P, ∑ j ∈ (l/g).divisors.filter (fun j => Q j ∧ H i j), _) = _
  rw [filter_swap]
  refine sum_congr rfl fun j hj => ?_
  have right (d : ℕ) (hd : d ∣ l/g) : Q d ↔ smallExclusive N g g d := by
    simpa only [Nat.gcd_comm l k, Q, g] using
      smallExclusive_reduce hl hk (u := d) (by simpa only [Nat.gcd_comm l k] using hd) N
  have left (i : ℕ) (hi : i ∣ k/g) : P i ↔ smallExclusive N g g i :=
    smallExclusive_reduce hk hl hi N
  have hjd := Nat.dvd_of_mem_divisors hj
  by_cases hqj : Q j
  · have hset : (k/g).divisors.filter (fun i => P i ∧ Q j ∧ H i j) =
        (k/g).divisors.filter (fun i => smallExclusive N g g i ∧ H i j) := by
      ext i
      simp only [mem_filter,hqj,true_and]
      exact and_congr_right (fun hi => and_congr_left (fun _ => left i (Nat.dvd_of_mem_divisors hi)))
    rw [hset, rightWeight, ite_eq_left ((right j hjd).mp hqj), blockNumer, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hid := Nat.dvd_of_mem_divisors (mem_filter.mp hi).1
    have hset₁ : ((k/g)/i).divisors.filter (fun e => P (i*e)) =
        ((k/g)/i).divisors.filter (fun e => smallExclusive N g g (i*e)) := by
      ext e
      simp only [mem_filter]
      exact and_congr_right (fun he => left (i*e)
        ((Nat.dvd_div_iff_mul_dvd hid).mp (Nat.dvd_of_mem_divisors he)))
    have hset₂ : ((l/g)/j).divisors.filter (fun e => Q (j*e)) =
        ((l/g)/j).divisors.filter (fun e => smallExclusive N g g (j*e)) := by
      ext e
      simp only [mem_filter]
      exact and_congr_right (fun he => right (j*e)
        ((Nat.dvd_div_iff_mul_dvd hjd).mp (Nat.dvd_of_mem_divisors he)))
    change (∑ e ∈ ((k/g)/i).divisors.filter (fun e => P (i*e)),
      ∑ f ∈ ((l/g)/j).divisors.filter (fun f => Q (j*f)), _) = _
    rw [hset₁,hset₂,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun f _ => ?_
    dsimp only [muR]; push_cast; ring
  · have hs : (k/g).divisors.filter (fun i => P i ∧ Q j ∧ H i j) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun _ _ h => hqj h.2.1
    rw [hs,sum_empty,rightWeight,ite_eq_right (fun h => hqj ((right j hjd).mpr h)),mul_zero,zero_mul]

private lemma BA_blockNumer {N a q t D k l g j R Y b L U : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hD : 0 < D) (hgg : k.gcd l = g)
    (hj : j ∈ (l/g).divisors) (hkq : k.Coprime (a*q)) (hlt : l.Coprime (a*t))
    (hkD : k.Coprime D) (hlD : l.Coprime D) (hgap : g ∣ max q t - min q t)
    (hr : crtRoots N a q t k l = {b}) :
    F_BA N a q t D k (g*j) R Y (Ico L U) =
      -((g : ℝ)/(k : ℝ))*blockNumer N D k l g j R Y b (Ico L U) := by
  have hg := hgg ▸ Nat.gcd_pos_of_pos_left l hk
  have hgl := hgg ▸ Nat.gcd_dvd_right k l
  have hjd := Nat.dvd_of_mem_divisors hj
  have hgj : g*j ∣ l := (Nat.dvd_div_iff_mul_dvd hgl).mp hjd
  have hgjp := Nat.pos_of_dvd_of_pos hgj hl
  have hgg' : k.gcd (g*j) = g := Nat.dvd_antisymm
    ((Nat.dvd_gcd (Nat.gcd_dvd_left k (g*j)) ((Nat.gcd_dvd_right _ _).trans hgj)).trans hgg.dvd)
    (Nat.dvd_gcd (hgg ▸ Nat.gcd_dvd_left k l) (dvd_mul_right g j))
  obtain ⟨c,_,hr'⟩ := crtRoots_eq_singleton (N := N) hk hgjp hkq (hlt.coprime_dvd_left hgj)
    (by rw [hgg']; exact hgap)
  let P := smallExclusive N g (g*j)
  have he (u : ℕ) (hu : u ∣ k/g) : P u ↔ smallExclusive N g g u := by
    have h := smallExclusive_reduce hk hgjp (u := u) (by rwa [hgg']) N
    rwa [hgg'] at h
  unfold F_BA
  dsimp only
  rw [hr',sum_singleton,hgg',Nat.mul_div_cancel_left j hg]
  have hre : (∑ i ∈ (k/g).divisors.filter (fun i => P i ∧ i*(g*j) ≤ R ∧ R < i*(g*j)*Y),
      ∑ e ∈ ((k/g)/i).divisors.filter (fun e => P (i*e)),
        ((g*i : ℕ) : ℝ)*muR e*discTerm D g (i*j) c (Ico L U)) =
      (g : ℝ)*blockNumer N D k l g j R Y b (Ico L U) := by
    unfold blockNumer
    have hs : (k/g).divisors.filter (fun i => P i ∧ i*(g*j) ≤ R ∧ R < i*(g*j)*Y) =
        (k/g).divisors.filter (fun i => smallExclusive N g g i ∧ g*(i*j) ≤ R ∧ R < g*(i*j)*Y) := by
      ext i
      simp only [mem_filter]
      apply and_congr_right
      intro hi
      rw [he i (Nat.dvd_of_mem_divisors hi), Nat.mul_left_comm i g j]
    rw [hs,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hid := Nat.dvd_of_mem_divisors (mem_filter.mp hi).1
    have hse : ((k/g)/i).divisors.filter (fun e => P (i*e)) =
        ((k/g)/i).divisors.filter (fun e => smallExclusive N g g (i*e)) := by
      ext e
      simp only [mem_filter]
      exact and_congr_right (fun h => he _ ((Nat.dvd_div_iff_mul_dvd hid).mp (Nat.dvd_of_mem_divisors h)))
    rw [hse,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have hb := clippedDisc_of_root (L := L) (U := U) (i := i) (j := j) hk hl hD hkq hlt hkD hlD
      (by rwa [hgg]) (by rwa [hgg]) (by rwa [hgg]) hr
    have hc := clippedDisc_of_root (L := L) (U := U) (i := i) (j := j) hk hgjp hD hkq
      (hlt.coprime_dvd_left hgj) hkD (hlD.coprime_dvd_left hgj) (by rwa [hgg'])
      (by rwa [hgg']) (by rw [hgg',Nat.mul_div_cancel_left j hg]) hr'
    rw [hgg] at hb
    rw [hgg'] at hc
    rw [← hc,hb,Nat.cast_mul]
    ring
  calc
    _ = -((g : ℝ)*blockNumer N D k l g j R Y b (Ico L U))/(k : ℝ) :=
      congrArg (fun z : ℝ => -z/(k : ℝ)) hre
    _ = _ := by ring

theorem BB_one_sided_expansion {N a q t D k l R Y L U : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hD : 0 < D) (hkq : k.Coprime (a*q)) (hlt : l.Coprime (a*t))
    (hkD : k.Coprime D) (hlD : l.Coprime D) (hgap : k.gcd l ∣ max q t - min q t) :
    let g := k.gcd l
    F_BB N a q t D k l R Y (Ico L U) =
      ∑ j ∈ (l/g).divisors, -(((g*j : ℕ) : ℝ)/(l : ℝ))*rightWeight N g l j *
        F_BA N a q t D k (g*j) R Y (Ico L U) := by
  intro g
  obtain ⟨b,_,hroot⟩ := crtRoots_eq_singleton (N := N) hk hl hkq hlt hgap
  rw [BB_blockNumer (Ico L U) hk hl hroot, sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [BA_blockNumer hk hl hD (g := g) rfl hj hkq hlt hkD hlD hgap hroot]
  let s := k.lcm l
  have hgs : g ∣ s := (Nat.gcd_dvd_left k l).trans (Nat.dvd_lcm_left k l)
  have hs := Nat.lcm_pos hk hl
  have hg := Nat.gcd_pos_of_pos_left l hk
  have hden : (((s/g : ℕ) : ℝ)*(g : ℝ))*(g : ℝ) = (k : ℝ)*(l : ℝ) := by
    exact_mod_cast (show s/g*g*g=k*l by rw [Nat.div_mul_cancel hgs,Nat.mul_comm s g,Nat.gcd_mul_lcm])
  have hden' : (((s/g : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hs hgs) hg).ne'
  change _ / (((s/g : ℕ) : ℝ)) = _
  push_cast
  field_simp [hden',show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne',show (l : ℝ) ≠ 0 by exact_mod_cast hl.ne']
  linear_combination -((j : ℝ)*rightWeight N g l j*blockNumer N D k l g j R Y b (Ico L U))*hden

private lemma abs_rightWeight_le (N g l j : ℕ) :
    |rightWeight N g l j| ≤ (((l/g)/j).divisors.card : ℝ) := by
  unfold rightWeight
  split_ifs
  · apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ ((l/g)/j).divisors.filter (fun e => smallExclusive N g g (j*e)), (1 : ℝ) := by
        apply sum_le_sum
        intro e _
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := e)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_filter_le _ _
  · rw [abs_zero]; positivity

theorem BB_row_bound {C B : ℝ} (hC : 0 < C) (hB : 1 ≤ B)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      C*(X : ℝ)^(4/5 : ℝ))
    (N a q t J K D l R G G₀ Y L U : ℕ)
    (hN : 3 ≤ N) (ha : 0 < a) (hq : 0 < q) (hJ : 0 < J)
    (hD : 0 < D) (hl : 0 < l) (hR : 0 < R) (hG : 0 < G)
    (hlt : l.Coprime (a*t)) (hlD : l.Coprime D)
    (hXD : ∀ x ∈ sourcePairs N a q J K, (prodNat x).Coprime D)
    (hτl : ∀ n ≤ l, (n.divisors.card : ℝ) ≤ B)
    (hτ : ∀ g ∈ l.divisors, ∀ m : ℕ, 1 ≤ m → m ≤ ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ →
      ((g*m).divisors.card : ℝ) ≤ B)
    (hτu : ∀ g ∈ l.divisors, ∀ u : ℕ, 1 ≤ u → u ≤ g*⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ →
      ((u*(a*q*N)*(l/g)).divisors.card : ℝ) ≤ B) :
    let S := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
    |∑ x ∈ (sourcePairs N a q J K).filter (fun x =>
      pairOK R G G₀ (max q t - min q t) (prodNat x) l),
      w_fn x * F_BB N a q t D (prodNat x) l R Y (Ico L U)| ≤
      (R : ℝ) * (B^3*(1+Real.log (S : ℝ))*(D.divisors.card : ℝ)*
        (2*C*B^3*(3+Real.log (N : ℝ))^3)*((((G₀*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ))) / (l : ℝ) := by
  intro S
  let T := l.divisors.filter (fun g => g ≤ G₀ ∧ g ∣ max q t - min q t)
  let P := (1+Real.log (S : ℝ))*(D.divisors.card : ℝ)*(2*C*B^3*(3+Real.log (N : ℝ))^3)
  let W := P*((((G₀*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ))
  let Z := ((R : ℝ)/(l : ℝ))*B*W
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have hS : 1 ≤ S := Nat.le_floor (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
  have hlogS := Real.log_nonneg (show (1 : ℝ) ≤ S by exact_mod_cast hS)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hlp : (0 : ℝ) < l := by exact_mod_cast hl
  rw [sum_by_source_gcd hl]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (le_trans (b := ∑ _g ∈ T, B*Z) (sum_le_sum ?_) ?_)
  · intro g hg
    obtain ⟨hgd,hgg,hgap⟩ := mem_filter.mp hg
    have hgp := Nat.pos_of_mem_divisors hgd
    have hgl := Nat.dvd_of_mem_divisors hgd
    let X := (sourcePairs N a q J K).filter (fun x => R ≤ G * (prodNat x).lcm l ∧ (prodNat x).gcd l = g)
    let c := fun j : ℕ => -(((g*j : ℕ) : ℝ)/(l : ℝ))*rightWeight N g l j
    have heq : (∑ x ∈ X, w_fn x * F_BB N a q t D (prodNat x) l R Y (Ico L U)) =
        ∑ j ∈ (l/g).divisors, c j * ∑ x ∈ X, w_fn x * F_BA N a q t D (prodNat x) (g*j) R Y (Ico L U) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hx',_,hkg⟩ := mem_filter.mp hx
      obtain ⟨hk,_,hkq⟩ := prod_source hx'
      have h := BB_one_sided_expansion (N := N) (R := R) (Y := Y) (L := L) (U := U)
        hk hl hD hkq hlt (hXD x hx') hlD (by rwa [hkg])
      dsimp only at h
      rw [hkg] at h
      rw [h,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [c]; ring
    rw [heq]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (le_trans (b := ∑ _j ∈ (l/g).divisors, Z) (sum_le_sum ?_) ?_)
    · intro j hj
      have hgj : g*j ∣ l := (Nat.dvd_div_iff_mul_dvd hgl).mp (Nat.dvd_of_mem_divisors hj)
      have hgjp := Nat.pos_of_dvd_of_pos hgj hl
      have hc : |c j| ≤ (((g*j : ℕ) : ℝ)/(l : ℝ))*B := by
        dsimp only [c]
        rw [abs_mul, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ ((g*j : ℕ) : ℝ)/(l : ℝ) by positivity)]
        exact mul_le_mul_of_nonneg_left ((abs_rightWeight_le ..).trans
          (hτl _ ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)))) (by positivity)
      have h' := BA_fixed_g hC hB hm N a q t J K D l (g*j) g R G Y L U hN ha hq hJ hD hl hgp hgl
        hgjp (dvd_mul_right _ _) hgj hR hG (hlt.coprime_dvd_left hgj) (hlD.coprime_dvd_left hgj)
        hgap hXD (hτ g hgd) (hτu g hgd)
      have hb : |∑ x ∈ X, w_fn x*F_BA N a q t D (prodNat x) (g*j) R Y (Ico L U)| ≤
          ((R/(g*j) : ℕ) : ℝ)*W := by
        apply h'.trans
        dsimp only [W]
        calc
          _ = ((R/(g*j) : ℕ) : ℝ)*(P*((((g*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ))) := by
            dsimp only [P,S]; ring
          _ ≤ _ := by gcongr
      rw [abs_mul]
      apply (mul_le_mul hc hb (abs_nonneg _) (by positivity)).trans
      have hp : (((g*j : ℕ) : ℝ))*((R/(g*j) : ℕ) : ℝ) ≤ R := by
        exact_mod_cast (show (g*j)*(R/(g*j)) ≤ R by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..)
      calc
        _ = ((((g*j : ℕ) : ℝ))*((R/(g*j) : ℕ) : ℝ))/(l : ℝ)*B*W := by ring
        _ ≤ _ := by dsimp only [Z]; gcongr
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hτl _ (Nat.div_le_self _ _)) hZ
  · rw [sum_const,nsmul_eq_mul]
    have ht := (by exact_mod_cast card_filter_le l.divisors _ : (T.card : ℝ) ≤ (l.divisors.card : ℝ)).trans
      (hτl l le_rfl)
    apply (mul_le_mul_of_nonneg_right ht (show 0 ≤ B*Z by positivity)).trans_eq
    dsimp only [P,W,Z]; ring

def nonCountKernel (N a q t D k l R Y : ℕ) (I : Finset ℕ) :=
  F_BB N a q t D k l R Y I + F_BA N a q t D k l R Y I + F_AB N a q t D k l R Y I -
    F_AA_dens N a q t D k l R Y I

private lemma pairForm_add (N a q t J K R G G₀ : ℕ) (F H : ℕ → ℕ → ℝ) :
    pairForm N a q t J K R G G₀ (fun k l => F k l + H k l) =
      pairForm N a q t J K R G G₀ F + pairForm N a q t J K R G G₀ H := by
  unfold pairForm
  simp only [mul_add,sum_add_distrib]

private lemma pairForm_sub (N a q t J K R G G₀ : ℕ) (F H : ℕ → ℕ → ℝ) :
    pairForm N a q t J K R G G₀ (fun k l => F k l - H k l) =
      pairForm N a q t J K R G G₀ F - pairForm N a q t J K R G G₀ H := by
  unfold pairForm
  simp only [mul_sub,sum_sub_distrib]

theorem nonCount_pair_bound {C B : ℝ} (hC : 0 < C) (hB : 1 ≤ B)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      C*(X : ℝ)^(4/5 : ℝ))
    (N a q t J K D R G G₀ Y L U : ℕ)
    (hN : 3 ≤ N) (ha : 0 < a) (hq : 0 < q) (ht : 0 < t) (hJ : 0 < J)
    (hD : 0 < D) (hR : 0 < R) (hG : 0 < G) (hY : 0 < Y) (hI : (Ico L U).card ≤ R)
    (hXD : ∀ p ∈ ({q,t} : Finset ℕ), ∀ x ∈ sourcePairs N a p J K, (prodNat x).Coprime D)
    (hτD : (D.divisors.card : ℝ) ≤ B) (hτl : ∀ n ≤ N, (n.divisors.card : ℝ) ≤ B)
    (hlog : 3+Real.log (N : ℝ) ≤ B)
    (hτ : ∀ l ≤ N, ∀ g ∈ l.divisors, ∀ m : ℕ, 1 ≤ m → m ≤ ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ →
      ((g*m).divisors.card : ℝ) ≤ B)
    (hτu : ∀ p ∈ ({q,t} : Finset ℕ), ∀ l ≤ N, ∀ g ∈ l.divisors, ∀ u : ℕ, 1 ≤ u →
      u ≤ g*⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ → ((u*(a*p*N)*(l/g)).divisors.card : ℝ) ≤ B) :
    let S := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
    |pairForm N a q t J K R G G₀ (fun k l => nonCountKernel N a q t D k l R Y (Ico L U))| ≤
      16*C*B^13*(R : ℝ)*((((G₀*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ)) := by
  intro S
  let ratio := ((((G₀*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ))
  let E := (R : ℝ)*(2*C*B^11*ratio)
  let Z := E*(2*(Real.log (N : ℝ))^2)
  have hr₀ : 0 ≤ ratio := by dsimp [ratio]; positivity
  have he : 0 ≤ E := by dsimp [E]; positivity
  have hlN : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hln := Real.log_nonneg hlN
  have hs₁ : 1 ≤ S := Nat.le_floor (Real.one_le_rpow hlN (by norm_num))
  have hsN : (S : ℝ) ≤ N := (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hlN (by norm_num))
  have hslog : 1+Real.log (S : ℝ) ≤ B := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < S from hs₁)) hsN
    linarith
  have hlogS := Real.log_nonneg (show (1 : ℝ) ≤ S by exact_mod_cast hs₁)
  have hcost (b : ℝ) (hb : b ≤ B^3) :
      b*(1+Real.log (S : ℝ))*(D.divisors.card : ℝ)*(2*C*B^3*(3+Real.log (N : ℝ))^3)*ratio ≤
        2*C*B^11*ratio := by
    calc
      _ ≤ B^3*B*B*(2*C*B^3*B^3)*ratio := by gcongr
      _ = _ := by ring
  have hQ : q ∈ ({q,t} : Finset ℕ) := mem_insert_self _ _
  have hT : t ∈ ({q,t} : Finset ℕ) := mem_insert_of_mem (mem_singleton_self _)
  have hBA (v w : ℕ) (hv : v ∈ ({q,t} : Finset ℕ)) (hw : w ∈ ({q,t} : Finset ℕ)) (hvp : 0 < v) :
      |pairForm N a v w J K R G G₀ (fun k l => F_BA N a v w D k l R Y (Ico L U))| ≤ Z := by
    apply pair_bound_of_rows hN he
    intro y hy
    obtain ⟨hl,hl',hlw⟩ := prod_source hy
    have hh := BA_row_bound hC hB hm N a v w J K D (prodNat y) R G G₀ Y L U hN ha hvp hJ
      hD hl hR hG hlw (hXD w hw y hy) (hXD v hv) (hτl _ hl') (hτ _ hl') (hτu v hv _ hl')
    apply hh.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hcost B (le_self_pow₀ hB (by decide : 3 ≠ 0))) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hAB : |pairForm N a q t J K R G G₀ (fun k l => F_AB N a q t D k l R Y (Ico L U))| ≤ Z := by
    rw [pairForm_swap]
    simpa only [AB_eq_BA_swap] using hBA t q hT hQ ht
  have hBB : |pairForm N a q t J K R G G₀ (fun k l => F_BB N a q t D k l R Y (Ico L U))| ≤ Z := by
    apply pair_bound_of_rows hN he
    intro y hy
    obtain ⟨hl,hl',hlt⟩ := prod_source hy
    have hh := BB_row_bound hC hB hm N a q t J K D (prodNat y) R G G₀ Y L U hN ha hq hJ hD hl
      hR hG hlt (hXD t hT y hy) (hXD q hQ) (fun n hn => hτl n (hn.trans hl')) (hτ _ hl') (hτu q hQ _ hl')
    apply hh.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hcost _ le_rfl) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hDens : |pairForm N a q t J K R G G₀ (fun k l => F_AA_dens N a q t D k l R Y (Ico L U))| ≤ Z := by
    have hh := density_pair_bound hC hB hm N a q t J K R G G₀ Y D (Ico L U) hN ha hq hJ hR hG hY hI
      (fun n _ hn => hτl n hn) (fun l hl g hg u hu hu' => hτu q hQ l hl g hg u hu
        (hu'.trans (Nat.le_mul_of_pos_right _ hs₁)))
    apply hh.trans
    have hrat : ((G₀ : ℝ)/(J : ℝ))^(1/5 : ℝ) ≤ ratio := by
      dsimp only [ratio]
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_right G₀ hs₁) (Nat.cast_nonneg _)
    have hpow : B^4 * B^3 ≤ B^11 := by rw [← pow_add]; exact pow_le_pow_right₀ hB (by decide)
    have hcoeff : 2*C*B^4*(3+Real.log (N : ℝ))^3 ≤ 2*C*B^11 := calc
      _ ≤ 2*C*B^4*B^3 := by gcongr
      _ ≤ 2*C*B^11 := by rw [mul_assoc (2*C)]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul hcoeff hrat (by positivity) (by positivity)) (Nat.cast_nonneg _)) (by positivity)
  unfold nonCountKernel
  rw [pairForm_sub,pairForm_add,pairForm_add]
  have htri {a b c d : ℝ} (ha : |a| ≤ Z) (hb : |b| ≤ Z) (hc : |c| ≤ Z) (hd : |d| ≤ Z) :
      |a+b+c-d| ≤ 4*Z := by
    have hs : |a+b+c-d| ≤ |a+b+c|+|d| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (a+b+c) 0 d
    linarith [abs_add_le a b, abs_add_le (a+b) c]
  apply (htri hBB (hBA q t hQ hT hq) hAB hDens).trans
  have hlog' : Real.log (N : ℝ) ≤ B := by linarith
  calc
    _ ≤ 4*(E*(2*B^2)) := by dsimp only [Z]; gcongr
    _ = _ := by dsimp only [E,ratio]; ring

theorem total_bound_of_pairs {N a h U V W M J K R G G₀ H : ℕ} (hN : 1 ≤ N)
    (ha : 1 ≤ a) (hR : 0 < R) {B Z : ℝ} (hB : 0 ≤ B) (hZ : 0 ≤ Z)
    (F : ℕ → ℕ → ℕ → ℕ → Finset ℕ → ℝ)
    (hτ : ∀ n ≤ N, (n.divisors.card : ℝ) ≤ B)
    (hF : ∀ q t : ℕ, 0 < q → q ≤ N → 0 < t → t ≤ N → ∀ L U' : ℕ, (Ico L U').card ≤ R →
      |pairForm N a q t J K R G G₀ (fun k l => F q t k l (Ico L U'))| ≤ Z*(R : ℝ)) :
    |totalForm N a h U V W M J K R G G₀ H F| ≤ ((N : ℝ)^2/(R : ℝ))*B^4*Z := by
  let Q := (Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
    q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
  let T (q : ℕ) := Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q))
  let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
  let I := fun q t v z => (Ico R (2*R)).filter (fun r : ℕ =>
    M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
  let FF := fun q t v z => pairForm N a q t J K R G G₀ (fun k l => F q t k l (I q t v z))
  have hQ : Q ⊆ Icc 1 ((N-1)/(a*R)) := filter_subset _ _
  have hqn (q : ℕ) (hq : q ∈ Q) := (mem_Icc.mp (hQ hq)).2.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have hc : Q.card * R ≤ N := by
    have hcard : Q.card ≤ (N-1)/(a*R) := by simpa [Nat.card_Icc] using card_le_card hQ
    calc
      _ ≤ ((N-1)/(a*R))*(a*R) := Nat.mul_le_mul hcard (Nat.le_mul_of_pos_left R ha)
      _ ≤ N := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have hh := outer_budget_R N R hR Q T VQ (A_fn N h U) FF B Z hB hZ hc hqn
    (fun _ _ => filter_subset _ _) (fun _ _ => filter_subset _ _) hτ
    (fun q _ v _ => A_fn_abs_le N h U q v) (by
      intro q hq t ht v _ z _
      have htQ := (mem_filter.mp ht).1
      have hq₁ := (mem_Icc.mp (hQ hq)).1
      have ht₁ := (mem_Icc.mp (hQ htQ)).1
      obtain ⟨L,U',hI⟩ := interval_I_is_Ico R M q v t z a N hN ha hq₁ ht₁
      change I q t v z = Ico L U' at hI
      dsimp only [FF]
      rw [hI]
      apply hF q t hq₁ (hqn q hq) ht₁ (hqn t htQ)
      rw [← hI]
      exact (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega))
  apply (le_of_eq ?_).trans hh
  congr 1
  unfold totalForm
  refine sum_congr rfl fun q _ => sum_congr rfl fun t _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun z _ => ?_
  dsimp only [FF,pairForm,sourcePairs]
  simp_rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_filter]
  have hy : ((S_fn N a t J).filter (fun y => K < prodNat y ∧
      pairOK R G G₀ (max q t-min q t) (prodNat x) (prodNat y))) =
      (S_fn N a t J).filter (fun y => K < prodNat y ∧ R ≤ G * (prodNat x).lcm (prodNat y) ∧
      (prodNat x).gcd (prodNat y) ≤ G₀ ∧ (prodNat x).gcd (prodNat y) ∣ max q t - min q t) := rfl
  rw [hy]
  refine sum_congr rfl fun y _ => ?_
  dsimp only [I]; ring

private lemma divisor_log_budget :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N : ℕ, 4 ≤ N →
      let B := A*(N : ℝ)^(1/10000000 : ℝ)
      1 ≤ B ∧ 3+Real.log (N : ℝ) ≤ B ∧ ∀ n ≤ N^50, (n.divisors.card : ℝ) ≤ B := by
  let δ : ℝ := 1/500000000
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨D,hD,hd⟩ := card_divisors_le_const_rpow δ hδ
  let A := D+3+1/δ
  have hDA : D ≤ A := by dsimp [A]; linarith [one_div_pos.mpr hδ]
  have hcA : 3+1/δ ≤ A := by dsimp [A]; linarith
  have hA : 1 ≤ A := by dsimp [A]; linarith [one_div_pos.mpr hδ]
  refine ⟨A,hA,?_⟩
  intro N hN B
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx' := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/10000000)
  have hB := one_le_mul_of_one_le_of_one_le hA hx'
  refine ⟨hB,?_,?_⟩
  · have hh := log_le_inv_mul_rpow δ hδ hx
    have hpow : (N : ℝ)^δ ≤ (N : ℝ)^(1/10000000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx (by norm_num [δ])
    calc
      _ ≤ 3*(N : ℝ)^(1/10000000 : ℝ) + (1/δ)*(N : ℝ)^(1/10000000 : ℝ) :=
        by exact add_le_add (by linarith) (hh.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
      _ = (3+1/δ)*(N : ℝ)^(1/10000000 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcA (by positivity)
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa only [Nat.divisors_zero,card_empty,Nat.cast_zero] using (zero_le_one.trans hB)
    calc
      _ ≤ D*(n : ℝ)^δ := hd _ hn'
      _ ≤ D*((N : ℝ)^50)^δ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) hδ.le) hD.le
      _ = D*(N : ℝ)^(1/10000000 : ℝ) := by
        rw [← Real.rpow_natCast (N : ℝ) 50, ← Real.rpow_mul (by positivity)]
        norm_num [δ]
      _ ≤ _ := mul_le_mul_of_nonneg_right hDA (by positivity)

private lemma ratio_budget (N : ℕ) (hN : 1 ≤ N) :
    let g := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
    let S := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
    let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
    ((((g*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ)) ≤ 2*(N : ℝ)^(-(69/1000000 : ℝ)) := by
  intro g S J
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  have hJ1 : 1 ≤ J := Nat.le_floor (Real.one_le_rpow hx (by norm_num))
  have hJp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J from hJ1)
  have hJr : (N : ℝ)^(1/2000 : ℝ) ≤ 2*(J : ℝ) := by
    have hh := Nat.lt_floor_add_one ((N : ℝ)^(1/2000 : ℝ))
    have h' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    change (N : ℝ)^(1/2000 : ℝ) < (J : ℝ)+1 at hh
    linarith
  have hgS : ((g*S : ℕ) : ℝ) ≤ (N : ℝ)^(31/200000 : ℝ) := by
    rw [Nat.cast_mul]
    apply (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)).trans_eq
    rw [← Real.rpow_add hp]; norm_num
  have hdiv : ((g*S : ℕ) : ℝ)/(J : ℝ) ≤ 2*(N : ℝ)^(-(69/200000 : ℝ)) := by
    rw [div_le_iff₀ hJp]
    apply hgS.trans
    calc
      _ = (N : ℝ)^(-(69/200000 : ℝ))*(N : ℝ)^(1/2000 : ℝ) := by rw [← Real.rpow_add hp]; norm_num
      _ ≤ (N : ℝ)^(-(69/200000 : ℝ))*(2*(J : ℝ)) := mul_le_mul_of_nonneg_left hJr (by positivity)
      _ = _ := by ring
  apply (Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1/5)).trans
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp.le]
  apply mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) _ (by positivity) (by norm_num)
  apply le_of_eq; congr 1; norm_num

abbrev MomentKernel := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ → ℝ

def frozenMoment (F : MomentKernel) (N a h V W R : ℕ) : ℝ :=
  totalForm N a h ⌊(N : ℝ)^(1/100 : ℝ)⌋₊ V W ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
    ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊ ⌊(N : ℝ)^(1/250 : ℝ)⌋₊ R ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊
    ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊ ⌊(N : ℝ)^(1/10 : ℝ)⌋₊ (fun q t k l I => F N a q t (h*N) k l R I)

def nonCountAt : MomentKernel := fun N a q t D k l R I =>
  nonCountKernel N a q t D k l R ⌊(N : ℝ)^(1/100000 : ℝ)⌋₊ I

def countAt : MomentKernel := fun N a q t D k l R I =>
  F_AA_count N a q t D k l R ⌊(N : ℝ)^(1/100000 : ℝ)⌋₊ I

def smallAt : MomentKernel := fun N a q t D k l R I =>
  F_small_d N a q t D k l R ⌊(N : ℝ)^(1/100000 : ℝ)⌋₊ I

theorem nonCount_total_bound {C : ℝ} (hC : 0 < C)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      C*(X : ℝ)^(4/5 : ℝ)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ N a h V W R : ℕ, 4 ≤ N → 1 ≤ a → 1 ≤ h → h ∣ a →
      a ≤ N^42 → h ≤ N^15 → 1 ≤ R →
      |frozenMoment nonCountAt N a h V W R| ≤ C'*((N : ℝ)^2/(R : ℝ))*(N : ℝ)^(-(1/200000 : ℝ)) := by
  obtain ⟨A,hA,hbudget⟩ := divisor_log_budget
  refine ⟨32*C*A^17,by positivity,?_⟩
  intro N a h V W R hN ha hh hha haN hhN hR
  let B := A*(N : ℝ)^(1/10000000 : ℝ)
  let S := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
  let G₀ := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
  let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
  let rat := ((((G₀*S : ℕ) : ℝ)/(J : ℝ))^(1/5 : ℝ))
  have hr₀ : 0 ≤ rat := by dsimp [rat]; positivity
  have hN1 : 1 ≤ N := by omega
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hp : (0 : ℝ) < N := by positivity
  obtain ⟨hB,hlog,hτ⟩ := hbudget N hN
  change 1 ≤ B at hB
  have hS : S ≤ N := by
    apply Nat.floor_le_of_le
    exact Real.rpow_le_self_of_one_le hx (by norm_num)
  have hJ : 1 ≤ J := Nat.le_floor (Real.one_le_rpow hx (by norm_num))
  have htN (n : ℕ) (hn : n ≤ N) : (n.divisors.card : ℝ) ≤ B :=
    hτ n (hn.trans (Nat.le_self_pow (by decide) N))
  have hguard (l g u p : ℕ) (hl : l ≤ N) (hg : g ≤ l) (hu : u ≤ g*S) (hpn : p ≤ N) :
      u*(a*p*N)*(l/g) ≤ N^50 := by
    calc
      _ ≤ (N*N)*(N^42*N*N)*N := Nat.mul_le_mul (Nat.mul_le_mul (hu.trans
        (Nat.mul_le_mul (hg.trans hl) hS)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul haN hpn)))
          ((Nat.div_le_self _ _).trans hl)
      _ = N^47 := by ring
      _ ≤ N^50 := Nat.pow_le_pow_right hN1 (by decide)
  have hτD : ((h*N).divisors.card : ℝ) ≤ B := hτ _ (calc
    h*N ≤ N^15*N := Nat.mul_le_mul_right _ hhN
    _ = N^16 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hN1 (by decide))
  let Z := 16*C*B^13*rat
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  unfold frozenMoment
  apply (total_bound_of_pairs hN1 ha hR (show 0 ≤ B by linarith) hZ _ htN ?_).trans
  swap
  · intro q t hq hqn ht htn L U' hI
    have hpn {p : ℕ} (hm : p ∈ ({q,t} : Finset ℕ)) : p ≤ N := by
      rcases mem_insert.mp hm with rfl | hm
      · exact hqn
      · simpa only [mem_singleton.mp hm] using htn
    have hf := nonCount_pair_bound hC hB hm N a q t J ⌊(N : ℝ)^(1/250 : ℝ)⌋₊ (h*N)
      R ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊ G₀ ⌊(N : ℝ)^(1/100000 : ℝ)⌋₊ L U'
      (by omega) ha hq ht hJ (Nat.mul_pos hh hN1) hR (Nat.le_floor (Real.one_le_rpow hx (by norm_num)))
      (Nat.le_floor (Real.one_le_rpow hx (by norm_num))) hI
      (fun p _ x hx' => (mem_filter.mp (mem_filter.mp hx').1).2.2.coprime_dvd_right
        (Nat.mul_dvd_mul_right (hha.trans (dvd_mul_right a p)) N))
      hτD htN hlog
      (fun l hl g hg m _ hms => hτ _ ((Nat.mul_le_mul
        ((Nat.le_of_dvd (by exact Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2)
          (Nat.dvd_of_mem_divisors hg)).trans hl) (hms.trans hS)).trans
          (by simpa only [← sq] using Nat.pow_le_pow_right hN1 (by decide : 2 ≤ 50))))
      (fun p hm l hl g hg u _ hu => hτ _ (hguard l g u p hl
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2) (Nat.dvd_of_mem_divisors hg)) hu (hpn hm)))
    apply hf.trans_eq
    dsimp only [Z,rat,S,G₀,J]; ring
  · have hratio := ratio_budget N hN1
    change rat ≤ _ at hratio
    have hpow : B^17*rat ≤ 2*A^17*(N : ℝ)^(-(1/200000 : ℝ)) := by
      calc
        _ ≤ B^17*(2*(N : ℝ)^(-(69/1000000 : ℝ))) := mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = 2*A^17*(N : ℝ)^((1/10000000 : ℝ)*17-69/1000000) := by
          dsimp only [B]
          rw [mul_pow,← Real.rpow_natCast ((N : ℝ)^(1/10000000 : ℝ)) 17, ← Real.rpow_mul hp.le,
            Real.rpow_sub hp,Real.rpow_neg hp.le]
          push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by positivity)
    calc
      _ = (16*C*((N : ℝ)^2/(R : ℝ)))*(B^17*rat) := by dsimp only [Z]; ring
      _ ≤ (16*C*((N : ℝ)^2/(R : ℝ)))*(2*A^17*(N : ℝ)^(-(1/200000 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring

def rowAssumptions (N a h V W R : ℕ) : Prop :=
  let L := Real.log (N : ℝ)
  1 ≤ a ∧ 1 ≤ h ∧ h ∣ a ∧ a.Coprime N ∧ (a : ℝ) ≤ L^42 ∧ (h : ℝ) ≤ L^15 ∧
    L^70 ≤ (V : ℝ) ∧ V ≤ W ∧ (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) ∧ 1 ≤ R ∧
    (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ)

def frozenBound (F : MomentKernel) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    ∀ a h V W R : ℕ, rowAssumptions N a h V W R →
      |frozenMoment F N a h V W R| ≤ C*(N : ℝ)^2/((R : ℝ)*(Real.log (N : ℝ))^52)

private lemma totalForm_add (N a h U V W M J K R G G₀ H : ℕ)
    (F H' : ℕ → ℕ → ℕ → ℕ → Finset ℕ → ℝ) :
    totalForm N a h U V W M J K R G G₀ H (fun q t k l I => F q t k l I + H' q t k l I) =
      totalForm N a h U V W M J K R G G₀ H F + totalForm N a h U V W M J K R G G₀ H H' := by
  unfold totalForm
  simp only [mul_add,sum_add_distrib]

theorem dense_moment_split {N a h V W R : ℕ} (hN : 1 ≤ N) (hh : 1 ≤ h) :
    frozenMoment F_dense N a h V W R =
      frozenMoment smallAt N a h V W R + frozenMoment nonCountAt N a h V W R +
      frozenMoment countAt N a h V W R := by
  unfold frozenMoment
  rw [← totalForm_add, ← totalForm_add]
  apply totalForm_congr
  intro q t k l I hk hl hg
  unfold nonCountAt smallAt countAt nonCountKernel
  rw [F_dense_eq_small_add_large (Y := ⌊(N : ℝ)^(1/100000 : ℝ)⌋₊),
    F_large_d_eq_four_parts N a q t (h*N) k l R I hN (Nat.mul_pos hh hN) hk hl hg]
  ring

theorem dense_minus_count_bound {C : ℝ} (hC : 0 < C)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      C*(X : ℝ)^(4/5 : ℝ)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ N a h V W R : ℕ, 4 ≤ N → rowAssumptions N a h V W R →
    |frozenMoment F_dense N a h V W R - frozenMoment countAt N a h V W R| ≤
      C'*(N : ℝ)^2/((R : ℝ)*(Real.log (N : ℝ))^52) := by
  obtain ⟨C₁,hC₁,h₁⟩ := small_d_total_bound
  obtain ⟨C₂,hC₂,h₂⟩ := nonCount_total_bound hC hm
  refine ⟨(C₁+C₂)*(10400000 : ℝ)^52,by positivity,?_⟩
  intro N a h V W R hN hhyp
  obtain ⟨ha,hh,hha,hcop,haL,hhL,hV,hVW,hW,hR,hRN⟩ := hhyp
  have hN1 : 1 ≤ N := by omega
  have hreal : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlog := Real.log_nonneg hreal
  have hbound : Real.log (N : ℝ) ≤ N := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < N by positivity)]
  have haN : a ≤ N^42 := by exact_mod_cast haL.trans (pow_le_pow_left₀ hlog hbound 42)
  have hhN : h ≤ N^15 := by exact_mod_cast hhL.trans (pow_le_pow_left₀ hlog hbound 15)
  have hs := h₁ N hN a h V W R ha hh hha hcop haL hhL hV hVW hW hR hRN
  have hb := h₂ N a h V W R hN ha hh hha haN hhN hR
  rw [dense_moment_split hN1 hh,add_sub_cancel_right]
  apply (abs_add_le _ _).trans ((add_le_add hs hb).trans ?_)
  have hpow := power_to_log52 (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  calc
    _ = ((C₁+C₂)*((N : ℝ)^2/(R : ℝ)))*(N : ℝ)^(-(1/200000 : ℝ)) := by ring
    _ ≤ ((C₁+C₂)*((N : ℝ)^2/(R : ℝ)))*((10400000 : ℝ)^52/(Real.log (N : ℝ))^52) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

theorem frozen_dense_iff_count {C : ℝ} (hC : 0 < C)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      C*(X : ℝ)^(4/5 : ℝ)) : frozenBound F_dense ↔ frozenBound countAt := by
  obtain ⟨B,hB,hgap⟩ := dense_minus_count_bound hC hm
  constructor <;> rintro ⟨A,hA,N₀,h₀,h⟩ <;> refine ⟨A+B,add_pos hA hB,N₀,h₀,?_⟩ <;>
    intro N hN he a h' V W R hr
  · have hh := h N hN he a h' V W R hr
    have hg := hgap N a h' V W R (h₀.trans hN) hr
    rw [abs_sub_comm] at hg
    have e (x y : ℝ) : |x| ≤ |x-y|+|y| := by simpa only [sub_add_cancel] using abs_add_le (x-y) y
    exact ((e _ _).trans (add_le_add hg hh)).trans_eq (by ring)
  · have hh := h N hN he a h' V W R hr
    have hg := hgap N a h' V W R (h₀.trans hN) hr
    have e (x y : ℝ) : |x| ≤ |x-y|+|y| := by simpa only [sub_add_cancel] using abs_add_le (x-y) y
    exact ((e _ _).trans (add_le_add hg hh)).trans_eq (by ring)

theorem count_zero_before_lcm {N a h V W R : ℕ}
    (hR : R*⌊(N : ℝ)^(1/20000 : ℝ)⌋₊ ≤ ⌊(N : ℝ)^(1/250 : ℝ)⌋₊^2) :
    frozenMoment countAt N a h V W R = 0 := by
  unfold frozenMoment
  apply (totalForm_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (F' := fun _ _ _ _ _ => 0) ?_).trans
  swap
  · intro q t k l I hk hl hg
    have hprod := Nat.mul_lt_mul_of_lt_of_le hk hl.le (show 0 < l by omega)
    have hn : ¬ k.lcm l ≤ R := by
      intro hs
      have h := (Nat.mul_le_mul hs hg).trans hR
      rw [Nat.mul_comm (k.lcm l),Nat.gcd_mul_lcm,sq] at h
      omega
    simp only [countAt,F_AA_count,hn,false_and,ite_false]
  · unfold totalForm; simp only [mul_zero,sum_const_zero]

theorem dense_bound_before_lcm {Cμ : ℝ} (hCμ : 0 < Cμ)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      Cμ*(X : ℝ)^(4/5 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N a h V W R : ℕ, 4 ≤ N → rowAssumptions N a h V W R →
      R*⌊(N : ℝ)^(1/20000 : ℝ)⌋₊ ≤ ⌊(N : ℝ)^(1/250 : ℝ)⌋₊^2 →
      |frozenMoment F_dense N a h V W R| ≤ C*(N : ℝ)^2/((R : ℝ)*(Real.log (N : ℝ))^52) := by
  obtain ⟨C,hC,h⟩ := dense_minus_count_bound hCμ hm
  refine ⟨C,hC,?_⟩
  intro N a h' V W R hN hh hR
  simpa only [count_zero_before_lcm hR,sub_zero] using h N a h' V W R hN hh

/-- Convert the Mertens component of `Conjectures.NegMoments.MertensLiouvilleRhClosure` to
the uniform initial-sum estimate used in the divisor strips. -/
theorem mertens_of_rh_envelope
    (H : ∃ c A x₀ : ℝ, 0 < c ∧ 0 < A ∧ Real.exp 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)| ≤
        A*Real.sqrt x*Real.exp (c*Real.sqrt (Real.log x)/Real.log (Real.log x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      C*(X : ℝ)^(4/5 : ℝ) := by
  obtain ⟨c,A,x₀,hc,hA,_,h⟩ := H
  let t := max x₀ (Real.exp (max (Real.exp 1) ((4*c)^2)))
  have ht : 0 < t := (Real.exp_pos _).trans_le (le_max_right ..)
  refine ⟨A+t,add_pos hA ht,?_⟩
  intro X
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp only [Icc_eq_empty_of_lt (by decide : 0 < 1),sum_empty,abs_zero,Nat.cast_zero,
      Real.zero_rpow (by norm_num : (4/5 : ℝ) ≠ 0),mul_zero,le_refl]
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hp : (0 : ℝ) < X := by linarith
  by_cases hx' : t ≤ X
  · have hh := h (X : ℝ) ((le_max_left ..).trans hx')
    rw [Nat.floor_natCast] at hh
    have hlog : max (Real.exp 1) ((4*c)^2) ≤ Real.log (X : ℝ) :=
      (Real.le_log_iff_exp_le hp).mpr ((le_max_right ..).trans hx')
    have hll : 1 ≤ Real.log (Real.log (X : ℝ)) := by
      have h' := (le_max_left ..).trans hlog
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h')).mpr h'
    have hsq : 4*c ≤ Real.sqrt (Real.log (X : ℝ)) := by
      calc 4*c = Real.sqrt ((4*c)^2) := (Real.sqrt_sq (by positivity)).symm
           _ ≤ _ := Real.sqrt_le_sqrt ((le_max_right ..).trans hlog)
    have hs : c*Real.sqrt (Real.log (X : ℝ))/Real.log (Real.log (X : ℝ)) ≤
        Real.log (X : ℝ)*(3/10 : ℝ) := by
      apply (div_le_self (by positivity) hll).trans
      have hh' := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (Real.log (X : ℝ)))
      nlinarith [Real.sq_sqrt (Real.log_nonneg hx)]
    have he : Real.exp (c*Real.sqrt (Real.log (X : ℝ))/Real.log (Real.log (X : ℝ))) ≤
        (X : ℝ)^(3/10 : ℝ) := by rw [Real.rpow_def_of_pos hp]; exact Real.exp_le_exp.mpr hs
    apply hh.trans
    calc
      _ ≤ A*Real.sqrt (X : ℝ)*(X : ℝ)^(3/10 : ℝ) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = A*(X : ℝ)^(4/5 : ℝ) := by
        rw [Real.sqrt_eq_rpow,mul_assoc,← Real.rpow_add hp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have htriv : |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ (X : ℝ) := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc _ ≤ ∑ _n ∈ Icc 1 X, (1 : ℝ) := sum_le_sum (fun n _ =>
              by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n))
           _ = _ := by simp [Nat.card_Icc]
    apply htriv.trans
    calc
      (X : ℝ) ≤ A+t := by linarith
      _ ≤ _ := le_mul_of_one_le_right (add_nonneg hA.le ht.le) (Real.one_le_rpow hx (by norm_num))

theorem dense_target_of_count {Cμ : ℝ} (hCμ : 0 < Cμ)
    (hm : ∀ X : ℕ, |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      Cμ*(X : ℝ)^(4/5 : ℝ)) (hc : frozenBound countAt) : (by
  classical
  exact
    let A := fun (N h U q v : ℕ) =>
      ∑ d ∈ (q/v).divisors.filter (fun d =>
          U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
            (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)
    let S := fun (N a q J : ℕ) =>
      ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
        x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))
    let w := fun x : ℕ × ℕ =>
      (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2
    let F := fun (N a q t D k l R : ℕ) (I : Finset ℕ) =>
      let s := k.lcm l
      let g := k.gcd l
      let Bₛ := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
      let E := fun (u v : ℕ) => ∏ p ∈ u.primeFactors.filter
        (fun p => ¬ p^u.factorization p ∣ v), p^u.factorization p
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ (s/g).divisors.filter (fun m =>
          R < g*m^2 ∧ Bₛ < E (g*m) l ∧ Bₛ < E (g*m) k),
          ∑ d ∈ m.divisors.filter (fun d => g*d ≤ R),
            (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
              (((I.filter (fun r => r.Coprime D ∧ r % (g*d) = b % (g*d))).card : ℝ) -
                ((I.card : ℝ)*(D.totient : ℝ)) / ((D : ℝ)*(g : ℝ)*(d : ℝ)))) / ((s/g : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
      let K := ⌊(N : ℝ)^(1/250 : ℝ)⌋₊
      let G := ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊
      let G₀ := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(1/10 : ℝ)⌋₊
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ R → (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        let Q : Finset ℕ := (Finset.Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
          q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
        let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
        |∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)),
          ∑ v ∈ VQ q, ∑ z ∈ VQ t,
            let I := (Finset.Ico R (2*R)).filter (fun r : ℕ =>
              M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
            ∑ x ∈ (S N a q J).filter (fun x : ℕ × ℕ => K < x.1*x.2), ∑ y ∈ (S N a t J).filter (fun y : ℕ × ℕ =>
              K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
                (x.1*x.2).gcd (y.1*y.2) ≤ G₀ ∧
                (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t),
                A N h U q v * A N h U t z * w x * w y *
                  F N a q t (h*N) (x.1*x.2) (y.1*y.2) R I| ≤ C * (N : ℝ)^2 / ((R : ℝ)*L^52)) := by
  intro A S w F
  obtain ⟨C,hC,N₀,h₀,h⟩ := (frozen_dense_iff_count hCμ hm).mpr hc
  refine ⟨C,hC,N₀,h₀,?_⟩
  intro N hN he L U M J K G G₀ H a h' V W R ha hh hha hcop haL hhL hV hVW hW hR hRN Q VQ
  exact h N hN he a h' V W R ⟨ha,hh,hha,hcop,haL,hhL,hV,hVW,hW,hR,hRN⟩

end

end GoldbachDenseDivisors
