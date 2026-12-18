import Conjectures.Cuts.Refute50dedb139308a54a51ea6c26.FirstCertificate

section
/- Elementary explicit parameters for the A113258 determinant argument.
All logarithms are natural. The computations here use real inequalities alone. -/
open Real
namespace OeisA113258.Direct

theorem log_five_bounds : (1.6 : ℝ) < log 5 ∧ log 5 < 1.62 := by
  have h₁ := Real.log_lt_log (by positivity : (0:ℝ)<2^37)
    (by norm_num : (2:ℝ)^37 < 5^16)
  have h₂ := Real.log_lt_log (by positivity : (0:ℝ)<5^3)
    (by norm_num : (5:ℝ)^3 < 2^7)
  rw [Real.log_pow, Real.log_pow] at h₁ h₂
  norm_num1 at h₁ h₂
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem DirectParameters_log_three_thousand : log (3000:ℝ) < 8.05 := by
  have hpow : (3000:ℝ) = 3*(2*5)^3 := by norm_num
  rw [hpow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
    Real.log_mul (by norm_num) (by norm_num)]
  -- 3*log(2)+3*log(5)+log(3)<8.05 using 3*log(5)<7*log(2).
  have h := Real.log_lt_log (by norm_num : 0<(5:ℝ)^3) (by norm_num : (5:ℝ)^3<2^7)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num1 at h ⊢
  linarith [Real.log_three_lt_d9,Real.log_two_lt_d9]

private theorem DirectParameters_log_six_thousand : log (6000:ℝ) < 9 := by
  rw [show (6000:ℝ) = 3000*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [DirectParameters_log_three_thousand,Real.log_two_lt_d9]

noncomputable def rows (p : ℝ) : ℕ := ⌊2*log p⌋₊+8
noncomputable def halfColumns (L : ℕ) (v : ℝ) : ℕ := ⌈3*L*v⌉₊

theorem rows_bounds {p : ℝ} (hp : 1 ≤ p) :
    2*log p+7 ≤ (rows p : ℝ) ∧ (rows p : ℝ) ≤ 2*log p+8 := by
  have hz : 0 ≤ 2*log p := by have := Real.log_nonneg hp; linarith
  dsimp [rows]
  push_cast
  constructor
  · linarith [Nat.lt_floor_add_one (2*log p)]
  · linarith [Nat.floor_le hz]

theorem columns_bounds (L : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    6*L*v ≤ (2*halfColumns L v : ℕ) ∧ (2*halfColumns L v : ℕ) ≤ 6*L*v+2 := by
  dsimp [halfColumns]
  push_cast
  have hz : 0 ≤ 3*(L:ℝ)*v := by positivity
  constructor
  · linarith [Nat.le_ceil (3*(L:ℝ)*v)]
  · linarith [Nat.ceil_lt_add_one hz]

private theorem DirectParameters_row_envelope {x k c : ℝ} (hk : 0 < k) (hx : k ≤ x)
    (hc : 8 ≤ c) (hlog : 2*log k+8 ≤ c) :
    (rows x : ℝ)^2*k ≤ c^2*x ∧ (rows x : ℝ)*k ≤ c*x := by
  have hx0 := hk.trans_le hx
  have hy : 0 < x/k := div_pos hx0 hk
  let s := √(x/k)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr ((le_div_iff₀ hk).mpr (by linarith))
  have hs2 : s^2*k = x := by dsimp [s]; rw [Real.sq_sqrt hy.le]; field_simp
  have hr := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
  have hslog : log s = log (x/k)/2 := Real.log_sqrt hy.le
  rw [Real.log_div hx0.ne' hk.ne'] at hslog
  have hL : (rows x : ℝ) ≤ c*s := by
    by_cases h1 : 1 ≤ x
    · have hh := (rows_bounds h1).2
      nlinarith [mul_nonneg (by linarith : 0≤c-4) (by linarith : (0 : ℝ) ≤ s - 1)]
    · have h0 : 2*log x ≤ 0 := by nlinarith [Real.log_nonpos hx0.le (by linarith : x≤1)]
      have he : rows x = 8 := by simp [rows,Nat.floor_of_nonpos h0]
      rw [he]; push_cast
      nlinarith [mul_nonneg (by linarith : 0≤c) (by linarith : (0 : ℝ) ≤ s - 1)]
  have h0 : 0 ≤ (rows x : ℝ) := by positivity
  have hsq := mul_self_le_mul_self h0 hL
  constructor
  · calc
      (rows x : ℝ)^2 * k ≤ (c*s)^2*k := mul_le_mul_of_nonneg_right (by nlinarith) hk.le
      _ = c^2*x := by rw [← hs2]; ring
  · calc
      (rows x : ℝ)*k ≤ (c*s)*k := mul_le_mul_of_nonneg_right hL hk.le
      _ ≤ c*x := by rw [← hs2]; nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hk.le) (by linarith) : 0≤c*k*s) (by linarith : (0 : ℝ) ≤ s - 1)]

/- Above either endpoint, the determinant exponent is smaller than the
negative logarithm forced by the factorial gap. -/
theorem endpoint_small {p : ℝ} (hp : 3000 ≤ p) :
    0.81 * (6*(rows p : ℝ)^2 + 2*rows p) < 0.96*(p-1) := by
  obtain ⟨h,h'⟩ := DirectParameters_row_envelope (by norm_num : (0:ℝ)<3000) hp
    (by norm_num : (8:ℝ)≤24.1) (by linarith [DirectParameters_log_three_thousand] : 2*log 3000+8 ≤ 24.1)
  nlinarith

theorem endpoint_large {p : ℝ} (hp : 6000 ≤ p) :
    0.81 * (6*(rows p : ℝ)^2 + 2*rows p) < 0.6*(p-1) := by
  obtain ⟨h,h'⟩ := DirectParameters_row_envelope (by norm_num : (0:ℝ)<6000) hp
    (by norm_num : (8:ℝ)≤26) (by linarith [DirectParameters_log_six_thousand] : 2*log 6000+8 ≤ 26)
  nlinarith

end OeisA113258.Direct
end

section
namespace OeisA113258.Direct

/- The positive logarithmic discrepancy bound needed for the direct cutoff. -/
def LogBound : Prop :=
  ∀ (H p b : ℕ), 3000 ≤ p → 3 ≤ b → p.Coprime H →
    0 < (p:ℝ)*Real.log b - H*Real.log 2 →
      -(0.81:ℝ)*(6*(rows p : ℝ)^2+2*rows p)*Real.log b <
        Real.log ((p:ℝ)*Real.log b-H*Real.log 2)

end OeisA113258.Direct
end

section
namespace OeisA113258.Direct
open Real

/- An upper estimate for a logarithmic discrepancy from a certified integer gap. -/
theorem discrepancy_of_gap {N F p b : ℕ} (hb : 3 ≤ b)
    (hF : 4*F ≤ N)
    (hlo : (2:ℕ)^N < b^p) (hhi : b^p < 2^N+2^(4*F)) :
    let L : ℝ := (p:ℝ)*log b - N*log 2
    0 < L ∧ log L < ((4:ℝ)*F - N)*log 2 ∧ (p:ℝ)*log b < (N+1)*log 2 := by
  dsimp only
  have hB : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hS : 0 < (2:ℝ)^N := by positivity
  have hT : 0 < (2:ℝ)^(4*F) := by positivity
  have hY : 0 < (b:ℝ)^p := by positivity
  have low : (2:ℝ)^N < (b:ℝ)^p := by exact_mod_cast hlo
  have high : (b:ℝ)^p < 2^N + 2^(4*F) := by exact_mod_cast hhi
  have small : (2:ℝ)^(4*F) ≤ 2^N := pow_le_pow_right₀ (by norm_num) hF
  have high2 : (b:ℝ)^p < 2^(N+1) := by rw [pow_succ]; linarith
  have lp := Real.log_lt_log hS low
  rw [Real.log_pow,Real.log_pow] at lp
  have lu := Real.log_lt_log hY high2
  rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at lu
  refine ⟨sub_pos.mpr lp, ?_, lu⟩
  have hratio : log ((b:ℝ)^p / 2^N) = (p:ℝ)*log b - N*log 2 := by
    rw [Real.log_div hY.ne' hS.ne', Real.log_pow, Real.log_pow]
  have hinc := Real.log_le_sub_one_of_pos (div_pos hY hS)
  rw [hratio] at hinc
  have hratio' : (b:ℝ)^p / 2^N - 1 < (2:ℝ)^(4*F) / 2^N := by
    rw [sub_lt_iff_lt_add]
    calc
      (b:ℝ)^p / 2^N < ((2:ℝ)^(4*F) + 2^N) / 2^N := div_lt_div_of_pos_right (by linarith) hS
      _ = _ := by rw [add_div, div_self hS.ne']
  have l2 := Real.log_lt_log (sub_pos.mpr lp) (hinc.trans_lt hratio')
  rw [Real.log_div hT.ne' hS.ne', Real.log_pow, Real.log_pow, Nat.cast_mul,
    Nat.cast_ofNat] at l2
  linarith

end OeisA113258.Direct
end

section
namespace OeisA113258.Direct
open Real

/- A logarithmic lower bound is incompatible with a factorial exponential gap
as soon as the determinant size falls below the stated fraction of p−1. -/
theorem endpoint_contradiction (h : LogBound) {N F p b : ℕ} {d : ℝ}
    (hthree : 3000 ≤ p) (hb : 3 ≤ b) (hc : p.Coprime N) (hd : 0 ≤ d)
    (hsize : d*N ≤ (N:ℝ)-4*F)
    (hrows : 0.81*(6*(rows p:ℝ)^2+2*rows p) < d*((p:ℝ)-1))
    (hF : 4*F ≤ N) (hlo : (2:ℕ)^N < b^p) (hhi : b^p < 2^N+2^(4*F)) : False := by
  obtain ⟨hpos,hgap,hup⟩ := discrepancy_of_gap hb hF hlo hhi
  have hl := h N p b hthree hb hc hpos
  have h2 : (0:ℝ) < log 2 := Real.log_pos (by norm_num)
  have h2b : log 2 ≤ log (b:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2≤b))
  have hb0 := h2.trans_le h2b
  have hbp : ((p:ℝ)-1)*log b ≤ (N:ℝ)*log 2 := by linarith only [hup,h2b]
  have hchain := calc
    0.81*(6*(rows p:ℝ)^2+2*rows p)*log b < (d*((p:ℝ)-1))*log b :=
      mul_lt_mul_of_pos_right hrows hb0
    _ = d*(((p:ℝ)-1)*log b) := by ring
    _ ≤ d*((N:ℝ)*log 2) := mul_le_mul_of_nonneg_left hbp hd
    _ = (d*N)*log 2 := by ring
    _ ≤ ((N:ℝ)-4*F)*log 2 := mul_le_mul_of_nonneg_right hsize h2.le
  linarith only [hl,hgap,hchain]

end OeisA113258.Direct
end

section
namespace OeisA113258.ValEval
def powAux (m b : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | k+1, e =>
    if e = 0 then 1 % m else
      let s := (powAux m b k (e/2))^2
      if e % 2 = 0 then s % m else s*b % m

def powMod (m b e : Nat) : Nat := powAux m b e e

def factStream (m : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, i, f =>
    let g := (i+1)*f % m
    g :: factStream m k (i+1) g

def residueTerms (m d n : Nat) : List Nat :=
  List.zipWith (powMod m) (factStream m n 0 (1 % m)) (factStream d n 0 (1 % d)).reverse

def rawResidue (m d n : Nat) : Nat := (residueTerms m d n).sum % m

def check (n q : Nat) : Bool :=
  match rawResidue (q^2) (q*(q-1)) n with
  | 0 => false
  | k+1 => (k+1) % q == 0

end OeisA113258.ValEval
end

section
namespace OeisA113258.ValEval

theorem powAux_eq (m b : Nat) : ∀ k e : Nat, e ≤ k → powAux m b k e = b^e % m := by
  intro k
  induction k with
  | zero => intro e h; have := Nat.eq_zero_of_le_zero h; subst e; rfl
  | succ k ih =>
    intro e h
    rw [powAux]
    split
    · rename_i hz; subst e; simp
    · rename_i hz
      rw [ih (e/2) (by omega)]
      split
      · rename_i he
        conv_rhs => rw [show e = (e/2)*2 by omega, pow_mul]
        exact (Nat.pow_mod _ _ _).symm
      · rename_i he
        conv_rhs => rw [show e = (e/2)*2+1 by omega, pow_succ, pow_mul]
        rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem powMod_eq (m b e : Nat) : powMod m b e = b^e % m :=
  powAux_eq m b e e (le_refl _)

theorem factStream_eq (m : Nat) (k i : Nat) :
    factStream m k i (i.factorial % m) =
    List.ofFn (fun x : Fin k => (i+1+x.val).factorial % m) := by
  induction k generalizing i with
  | zero => simp [factStream]
  | succ k ih =>
    rw [factStream, List.ofFn_succ]
    have hg : (i+1)*(i.factorial % m) % m = (i+1).factorial % m := by
      rw [Nat.factorial_succ, Nat.mul_mod_mod]
    rw [hg, ih]
    simp only [Fin.val_zero, Nat.add_zero, List.cons.injEq, true_and]
    congr 1
    funext j
    congr 2
    simp only [Fin.val_succ]
    omega

theorem residueTerms_eq (m d n : Nat) :
    residueTerms m d n = List.ofFn (fun i : Fin n =>
      powMod m ((i.val+1).factorial % m) ((n-i.val).factorial % d)) := by
  unfold residueTerms
  rw [← Nat.factorial_zero, factStream_eq, factStream_eq]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    have hii : i < n := by simpa using hj
    simp only [Nat.factorial_zero, Nat.zero_add]
    have he : 1 + (n-1-i) = n-i := by omega
    rw [Nat.add_comm 1 i, he]

theorem rawResidue_eq (m d n : Nat)
    (hc : ∀ i : Fin n, (((i.val+1).factorial : Nat) : ZMod m)^d = 1) :
    rawResidue m d n =
      (∑ i ∈ Finset.range n, (i+1).factorial ^ (n-i).factorial) % m := by
  unfold rawResidue
  rw [residueTerms_eq, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [powMod_eq, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod,
      ← pow_eq_pow_mod _ (hc i)]

def seq (n : Nat) : Nat := ∑ i ∈ Finset.range n, (i+1).factorial ^ (n-i).factorial

/- Evaluate the exact sequence in the upstream statement for a prime q above the index. -/
theorem squareResidue_eq {q n : Nat} (hq : q.Prime) (hnq : n < q) :
    rawResidue (q^2) (q*(q-1)) n = seq n % (q^2) := by
  apply rawResidue_eq
  intro i
  have hc : (i.val+1).factorial.Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (by rw [hq.dvd_factorial]; omega)).symm
  have hm := (ZMod.natCast_eq_natCast_iff _ _ (q^2)).mpr (Nat.ModEq.pow_totient (hc.pow_right 2))
  simpa [Nat.totient_prime_pow_succ hq] using hm

/- A witness with a single factor q automatically handles every p at its index. -/
theorem not_power_of_squareResidue {q n : Nat} (hq : q.Prime) (hnq : n < q)
    (hz : rawResidue (q^2) (q*(q-1)) n ≠ 0)
    (hd : q ∣ rawResidue (q^2) (q*(q-1)) n)
    {p b : Nat} (hp : 2 ≤ p) : seq n ≠ b^p := by
  rw [squareResidue_eq hq hnq] at hz hd
  have hqq : q ∣ q^2 := by exact dvd_pow_self _ (by decide)
  have hdiv : q ∣ seq n := (Nat.dvd_mod_iff hqq).1 hd
  intro he
  rw [he] at hdiv
  have hq2 := pow_dvd_pow_of_dvd_of_le (hq.dvd_of_dvd_pow hdiv) hp
  exact hz (Nat.mod_eq_zero_of_dvd (he ▸ hq2))



end OeisA113258.ValEval
end

section
namespace OeisA113258.ValEval
def rows0 : List (Nat × Nat) := [(9,113),(10,11069)]
theorem checked0 : rows0.all (fun x => check x.1 x.2) = true := by decide +kernel
end OeisA113258.ValEval
end

section
namespace OeisA113258.ValEval
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valCheck_sound {n q : Nat} (hp : q.Prime) (hn : n<q) (hc : ValEval.check n q = true)
    {e b : Nat} (he : 2 ≤ e) : seq n ≠ b^e := by
  unfold ValEval.check at hc
  cases h : rawResidue (q^2) (q*(q-1)) n with
  | zero => simp [h] at hc
  | succ k =>
    have hk : (k+1) % q = 0 := by simpa only [h, beq_iff_eq] using hc
    apply not_power_of_squareResidue hp hn _ _ he
    · rw [h]; exact Nat.succ_ne_zero _
    · rw [h]; exact Nat.dvd_of_mod_eq_zero hk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def isPrimeTrial (q : Nat) : Bool :=
  decide (2 ≤ q) && (List.range (q.sqrt+1)).all (fun d => decide (d < 2 ∨ q % d ≠ 0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem isPrimeTrial_sound {q : Nat} (h : isPrimeTrial q = true) : q.Prime := by
  rcases Bool.and_eq_true_iff.mp h with ⟨h1,h2⟩
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true h1, ?_⟩
  intro d hd hq hdvd
  have hle : d < q.sqrt+1 := by omega
  have := List.all_eq_true.mp h2 d (List.mem_range.mpr hle)
  have hr : d<2 ∨ q % d ≠ 0 := of_decide_eq_true this
  exact (hr.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdvd)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tableWellFormed (xs : List (Nat × Nat)) : Bool :=
  xs.all (fun x => isPrimeTrial x.2 && decide (x.1<x.2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem notPower_of_valuationTable (rows : List (Nat × Nat))
    (arith : rows.all (fun x => ValEval.check x.1 x.2) = true)
    (domain : tableWellFormed rows = true)
    {n q : Nat} (hmem : (n,q) ∈ rows) {e b : Nat} (he : 2 ≤ e) :
    (∑ i ∈ Finset.range n, (i+1).factorial ^ (n-i).factorial) ≠ b^e := by
  have ha := List.all_eq_true.mp arith (n,q) hmem
  have ht := List.all_eq_true.mp domain (n,q) hmem
  have hh := Bool.and_eq_true_iff.mp ht
  have ht' : q.Prime ∧ n < q := ⟨isPrimeTrial_sound hh.1, of_decide_eq_true hh.2⟩
  exact valCheck_sound ht'.1 ht'.2 ha he

set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem firstValuationTable_correct {n q : Nat} (hmem : (n,q) ∈ ValEval.rows0)
    {e b : Nat} (he : 2 ≤ e) :
    (∑ i ∈ Finset.range n, (i+1).factorial ^ (n-i).factorial) ≠ b^e :=
  notPower_of_valuationTable _ ValEval.checked0 (by decide +kernel) hmem he

end OeisA113258.ValEval
end

section
/- Reduction of the A113258 exponent cutoff to the direct determinant inequality. -/
namespace OeisA113258.Direct
open Real

private theorem DirectSequence_odd_partial_sum (n t : ℕ) : Odd (FactorialSeries.partialSum n (t+1)) := by
  induction t with
  | zero => simp [FactorialSeries.partialSum]
  | succ t ih =>
    change Odd (FactorialSeries.partialSum n (t+1) + (t+2).factorial ^ (n-(t+1)).factorial)
    apply ih.add_even
    apply Even.pow_of_ne_zero _ (Nat.factorial_pos _).ne'
    exact even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide) (by omega))

/- The direct logarithmic estimate supplies the complete finite exponent cutoff. -/
theorem analyticCutoff_of_logBound (h : LogBound) : AnalyticCutoff := by
  intro n p b hn hp hab
  by_cases hsmall : n ≤ 10
  · have hor : n = 9 ∨ n = 10 := by omega
    rcases hor with rfl | rfl
    · exact False.elim (ValEval.firstValuationTable_correct (n:=9) (q:=113) (by decide +kernel) hp.two_le hab)
    · exact False.elim (ValEval.firstValuationTable_correct (n:=10) (q:=11069) (by decide +kernel) hp.two_le hab)
  have hnp := exponent_factors_ge_index (by omega : 4 < n) hp (dvd_refl p) hp.two_le hab
  have hterm : FactorialSeries.term n = a n := by
    simp only [FactorialSeries.term, FactorialSeries.partialSum_eq, a]
  have ht : Odd (FactorialSeries.term n) := by
    simpa only [show n-1+1 = n by omega, FactorialSeries.term] using DirectSequence_odd_partial_sum n (n-1)
  rw [hterm, hab] at ht
  have hodd := (Nat.odd_pow_iff hp.ne_zero).mp ht
  obtain ⟨hlo,hi⟩ := FactorialSeries.gap_bounds hn
  rw [hterm, hab] at hlo hi
  have hbase : 1 < b := by
    by_contra! hb
    have hsmall := Nat.pow_le_pow_left hb p
    simp only [one_pow] at hsmall
    have hpos : 0 < 2^(n-1).factorial := by positivity
    omega
  have hb : 3 ≤ b := by obtain ⟨k,hk⟩ := hodd; omega
  have hc : p.Coprime (n-1).factorial := hp.coprime_iff_not_dvd.mpr (by
    rw [hp.dvd_factorial]; omega)
  have hfac : (n-1).factorial = (n-1)*(n-2).factorial := by
    rw [show n-1 = n-2+1 by omega, Nat.factorial_succ]
  have hten : 10*(n-2).factorial ≤ (n-1).factorial := by
    rw [hfac]; exact Nat.mul_le_mul_right _ (by omega)
  have hfour : 4*(n-2).factorial ≤ (n-1).factorial := by omega
  constructor
  · by_contra! hp6
    have hr : 6000 ≤ (p:ℝ) := by exact_mod_cast hp6
    have htR : 10*((n-2).factorial:ℝ) ≤ (n-1).factorial := by exact_mod_cast hten
    exact endpoint_contradiction h (by omega) hb hc (by norm_num : (0:ℝ)≤0.6)
      (by linarith only [htR]) (endpoint_large hr) hfour hlo hi
  · by_cases h100 : n ≤ 100
    · exact Or.inr h100
    left
    by_contra! hp3
    have hr : 3000 ≤ (p:ℝ) := by exact_mod_cast hp3
    have hhundred : 100*(n-2).factorial ≤ (n-1).factorial := by
      rw [hfac]; exact Nat.mul_le_mul_right _ (by omega)
    have htR : 100*((n-2).factorial:ℝ) ≤ (n-1).factorial := by exact_mod_cast hhundred
    exact endpoint_contradiction h hp3 hb hc (by norm_num : (0:ℝ)≤0.96)
      (by linarith only [htR]) (endpoint_small hr) hfour hlo hi

/- Published-problem statement reduced to the direct logarithm inequality and finite residues. -/
end OeisA113258.Direct
end

section
open Real
namespace OeisA113258.Direct

private theorem DirectAdmissible_logK_small {K : ℝ} (hK : 100 ≤ K) : log K ≤ K/20 := by
  have h100 : log (100:ℝ) < 5 := by
    rw [show (100:ℝ) = (2*5)^2 by norm_num, log_pow, log_mul (by norm_num) (by norm_num)]
    norm_num1
    linarith [Real.log_two_lt_d9, log_five_bounds.2]
  have hr := Real.log_le_sub_one_of_pos (by linarith : 0 < K/100)
  rw [Real.log_div (by linarith) (by norm_num)] at hr
  linarith

/- A conservative upper bound for the normalized contribution of N!, where
N=KL, and the exp(N) cost from summing the Taylor terms. -/
private theorem DirectAdmissible_log_dimension_overhead {K L : ℝ} (hK : 100 ≤ K) (hL : 0 < L) (hle : L ≤ K) :
    (2*log (K*L)+2)/K ≤ 0.22 := by
  have hK0 : 0 < K := by linarith
  have hl := Real.log_le_log hL hle
  rw [Real.log_mul hK0.ne' hL.ne']
  apply (div_le_iff₀ hK0).mpr
  linarith [DirectAdmissible_logK_small hK]

/- Establish the strict determinant parameter inequality after normalization.
Here v=log b, H=(n−1)!, B=((R−1)p+(S−1)H)/2, S=2L, R≤K/2+L.
The parameter F is log of the product of j! for j<K. -/
theorem parameter_inequality {p H v K L R F B : ℝ}
    (hp : 3000 ≤ p) (hv : 1 ≤ v) (hL : 17 ≤ L) (hlog : 2*log p+7 ≤ L)
    (hK : 6*L*v ≤ K) (hR : 0<R) (hRK : R ≤ K/2+L)
    (hH : H*log 2 ≤ p*v) (hB : 0<B)
    (hBval : 2*B ≤ R*p + 2*L*H)
    (hfac : K*(K-1)*log K - 2*K*(K-1) ≤ 2*F) :
    K*(7/8*L-1)*log 5 >
      2*log (K*L)+2 + (K-1)*log B - 2/K*F +
      (1/4 - K/(24*R))*L*(R*(6*log 2) + 2*L*(6*v)) := by
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < p := by linarith
  have h6 : 6*L ≤ K := by nlinarith [mul_nonneg hL0.le (by linarith : 0 ≤ v-1)]
  have hK0 : 0 < K := by linarith
  have hRmax : R ≤ 2/3*K := by linarith
  have hcor : 1/4 - K/(24*R) ≤ 3/16 := by
    have hh : 1/16 ≤ K/(24*R) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have harg : 0 ≤ L*(R*(6*log 2)+2*L*(6*v)) := by
    have hl := Real.log_two_gt_d9
    positivity
  have hlog2 : log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hsum : R*(6*log 2) + 2*L*(6*v) ≤ 4.8*K := by
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hlog2)]
  have hg : (1/4 - K/(24*R))*L*(R*(6*log 2) + 2*L*(6*v)) ≤ 0.9*K*L := by
    have h := mul_le_mul_of_nonneg_right hcor harg
    have h' := mul_le_mul_of_nonneg_left hsum hL0.le
    nlinarith only [h,h']
  have hH' : H ≤ 1.5*p*v := by
    by_cases hh : 0 ≤ H
    · nlinarith [mul_nonneg hh (sub_nonneg.mpr (le_of_lt (by linarith [Real.log_two_gt_d9] : 2/3<log 2)))]
    · have hpos : 0 ≤ p*v := mul_nonneg hP0.le (by linarith)
      linarith
  have hB' : B ≤ (3/5)*K*p := by
    have he := mul_le_mul_of_nonneg_right hRmax hP0.le
    have hf := mul_le_mul_of_nonneg_left hH' hL0.le
    have hj := mul_le_mul_of_nonneg_right hK hP0.le
    have hkp := mul_pos hK0 hP0
    nlinarith only [he,hf,hj,hBval,hkp]
  have hlogB : log B ≤ log K + log p-0.4 := by
    have hh := Real.log_le_log hB hB'
    rw [Real.log_mul (by positivity) hP0.ne',Real.log_mul (by norm_num) hK0.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/5)]
  have hFI : (K-1)*log K-2*(K-1) ≤ 2/K*F := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hK0).mpr (by linarith only [hfac])
  have hK100 : 100 ≤ K := by linarith
  have hOF := (div_le_iff₀ hK0).mp (DirectAdmissible_log_dimension_overhead hK100 hL0 (by linarith))
  have hcoeff := mul_le_mul_of_nonneg_left hlogB (by linarith : 0 ≤ K-1)
  have hlogp : 0.4 ≤ log p := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤p)
    linarith [Real.log_two_gt_d9]
  have hcut : (7/8*L-1)*log 5 > 0.9*L+log p+1.82 := by
    have q₁ := mul_le_mul_of_nonneg_left (log_five_bounds.1.le) hL0.le
    nlinarith [log_five_bounds.2]
  have hfinish := mul_lt_mul_of_pos_left hcut hK0
  nlinarith only [hfinish,hOF,hcoeff,hFI,hg,hlogp]

end OeisA113258.Direct
end

section
namespace OeisA113258.Analysis
open Real Finset

/- A single factorial dominates the corresponding term in the exponential series. -/
theorem log_factorial_lower (j : ℕ) (hj : 0 < j) :
    (j:ℝ)*log j-j ≤ log (j.factorial : ℝ) := by
  have hjp : 0 < (j:ℝ) := by exact_mod_cast hj
  have hfp : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (x:=(j:ℝ)) (by positivity) j)
  rw [Real.log_div (by positivity) hfp.ne', Real.log_pow, Real.log_exp] at h
  linarith

/- Uniform factorial lower bound with a common logarithm on each summand. -/
theorem log_factorial_lower_at (j K : ℕ) (hj : 0 < j) (hK : 0 < K) :
    (j:ℝ)*log K-K ≤ log (j.factorial:ℝ) := by
  have hjp : 0 < (j:ℝ) := by exact_mod_cast hj
  have hKp : 0 < (K:ℝ) := by exact_mod_cast hK
  have h := Real.log_le_sub_one_of_pos (show 0 < (K:ℝ)/j by positivity)
  rw [Real.log_div hKp.ne' hjp.ne'] at h
  have hm := mul_le_mul_of_nonneg_right h hjp.le
  simp only [sub_mul, div_mul_cancel₀ _ hjp.ne', one_mul] at hm
  nlinarith [log_factorial_lower j hj]

/- Twice the logarithm of the product of the factorials 0!,..., (K−1)!. -/
theorem log_product_factorials_lower (K : ℕ) (hK : 1 ≤ K) :
    (K:ℝ)*(K-1)*log K-2*(K:ℝ)*(K-1) ≤ 2*log (∏ j ∈ range K, (j.factorial : ℝ)) := by
  cases K with
  | zero => omega
  | succ k =>
    rw [Real.log_prod (fun i _ => (show (i.factorial:ℝ) ≠ 0 by positivity)), Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one, add_zero]
    have ht : 2*(∑ j ∈ range k, ((j:ℝ)+1)) = (k:ℝ)*(k+1) := by
      induction k with
      | zero => simp
      | succ q ih => rw [Finset.sum_range_succ]; push_cast; linarith [ih (by omega)]
    have hs := Finset.sum_le_sum (s:=range k) (fun j _ => log_factorial_lower_at (j+1) (k+1) (by omega) (by omega))
    simp only [Nat.cast_add, Nat.cast_one, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hs
    push_cast
    nlinarith [congrArg (fun x : ℝ => x * log ((k:ℝ)+1)) ht]

end OeisA113258.Analysis
end

section
open Real Finset
namespace OeisA113258.Direct

theorem seventeen_rows {p : ℝ} (hp : 3000 ≤ p) : 17 ≤ (rows p : ℝ) := by
  have h : log ((3:ℝ)^5) ≤ log p := Real.log_le_log (by positivity) (by norm_num; linarith)
  rw [log_pow] at h
  norm_num1 at h
  linarith [(rows_bounds (by linarith : 1≤p)).1, Real.log_three_gt_d9]

theorem row_square {p : ℝ} (hp : 3000 ≤ p) : (rows p : ℝ)^2 ≤ p := by
  have hz : 0 ≤ (rows p : ℝ) := by positivity
  nlinarith [endpoint_small hp]

noncomputable def radiusScale (p H R L : ℕ) : ℝ :=
  ((p:ℝ)*((R:ℝ)-1) + (H:ℝ)*(2*(L:ℝ)-1))/2

/- This is the actual parameter premise of the specialized determinant bound.
The polynomial grid uses R=L+J−1, S=2L, K=2J. -/
theorem parameters_for_sequence (p H b : ℕ) (hp : 3000 ≤ p) (hb : 3 ≤ b)
    (horder : (H:ℝ)*log 2 ≤ p*log b) :
    let L := rows p
    let J := halfColumns L (log b)
    let K := 2*J
    let R := L+J-1
    let B := radiusScale p H R L
    0<J ∧ 0<L ∧ 1<R ∧ 2*L ≤ p ∧ 0<B ∧
    (K:ℝ)*(7/8*(L:ℝ)-1)*log 5 >
      2*log ((K:ℝ)*L)+2+((K:ℝ)-1)*log B -
      2/(K:ℝ)*(∑ j ∈ range K, log (j.factorial:ℝ)) +
      (1/4-(K:ℝ)/(24*R))*L*((R:ℝ)*(6*log 2)+2*L*(6*log b)) := by
  intro L J K R B
  have hp' : (3000:ℝ) ≤ p := by exact_mod_cast hp
  have hv : 1 ≤ log (b:ℝ) := by
    have h := log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hb : (3:ℝ)≤b)
    linarith [Real.log_three_gt_d9]
  have hl : 17 ≤ (L:ℝ) := seventeen_rows hp'
  have hK : 6*(L:ℝ)*log b ≤ K := (columns_bounds L (by linarith : 0≤log b)).1
  have hKcast : (K:ℝ) = 2*(J:ℝ) := by dsimp [K]; push_cast; rfl
  have hLpos : 0<L := by exact_mod_cast (by linarith : (0:ℝ)<L)
  have hJpos : 0<J := by
    by_contra! he
    have he0 : J=0 := by omega
    rw [hKcast,he0] at hK
    norm_num1 at hK
    nlinarith [mul_nonneg (by linarith : 0 ≤ (L:ℝ)) (by linarith : 0 ≤ log b-1)]
  have hRcast : (R:ℝ) = (L:ℝ)+J-1 := by
    dsimp [R]; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hRgt : 1 < R := by
    have : 1 < L := by exact_mod_cast (by linarith : (1:ℝ)<L)
    dsimp [R]; omega
  have hRgt' : (1:ℝ)<R := by exact_mod_cast hRgt
  have hs : 2*L ≤ p := by
    have hsq : (L:ℝ)^2 ≤ p := row_square hp'
    exact_mod_cast (by nlinarith [mul_nonneg (by linarith : 0≤(L:ℝ)) (by linarith : 0≤(L:ℝ)-2)] : (2:ℝ)*L≤p)
  have hBpos : 0<B := by
    dsimp only [B,radiusScale]; have hp0 : (0:ℝ)<p := by linarith
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos hp0 (by linarith)) (mul_nonneg (Nat.cast_nonneg _) (by linarith))) (by norm_num)
  refine ⟨hJpos,hLpos,hRgt,hs,hBpos,?_⟩
  have hf := Analysis.log_product_factorials_lower K (by dsimp [K]; omega)
  rw [Real.log_prod (fun j _ => by exact_mod_cast (Nat.factorial_pos j).ne')] at hf
  apply parameter_inequality (H := (H:ℝ)) hp' hv hl (rows_bounds (by linarith : 1≤(p:ℝ))).1 hK (by linarith) (by linarith) horder hBpos _ hf
  dsimp only [B,radiusScale]
  nlinarith [Nat.cast_nonneg (α:=ℝ) H]

end OeisA113258.Direct
end
