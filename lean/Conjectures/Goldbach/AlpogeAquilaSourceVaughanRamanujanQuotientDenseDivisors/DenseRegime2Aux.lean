import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientDenseDivisors.LargeDCounts
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.PolyaVinogradov

open Finset

namespace GoldbachDenseDivisors

noncomputable section

def regime2Pred (N : ℕ) (x y : ℕ × ℕ) : Prop :=
  ⌊(N : ℝ) ^ ((3 : ℝ) / 100)⌋₊ < x.1 * x.2 ∧
    ⌊(N : ℝ) ^ ((3 : ℝ) / 100)⌋₊ < y.1 * y.2

theorem regime2_iff_not_min (N : ℕ) (x y : ℕ × ℕ) :
    regime2Pred N x y ↔
      ¬ min (prodNat x) (prodNat y) ≤ ⌊(N : ℝ) ^ ((3 : ℝ) / 100)⌋₊ := by
  rw [not_le, lt_min_iff]
  rfl

def regime2CountAt : MomentKernel := fun N a q t D k l R I =>
  if ⌊(N : ℝ) ^ ((3 : ℝ) / 100)⌋₊ < k ∧ ⌊(N : ℝ) ^ ((3 : ℝ) / 100)⌋₊ < l
    then countAt N a q t D k l R I else 0

def frozenMomentRegime2 (N a h V W R : ℕ) : ℝ :=
  frozenMoment regime2CountAt N a h V W R

theorem regime2_count_entry (N a q t D R : ℕ) (I : Finset ℕ) (x y : ℕ × ℕ) :
    regime2CountAt N a q t D (prodNat x) (prodNat y) R I =
      @ite ℝ (regime2Pred N x y) (by unfold regime2Pred; infer_instance)
        (countAt N a q t D (prodNat x) (prodNat y) R I) 0 := rfl

theorem regime2_period_support {B k l R G₀ : ℕ} (hk : B < k) (hl : B < l)
    (hg : k.gcd l ≤ G₀) (hs : k.lcm l ≤ R) :
    (B+1)^2 ≤ R*G₀ ∧ max k l ≤ (R*G₀)/(B+1) := by
  have hkl : k*l ≤ R*G₀ := by
    rw [← Nat.gcd_mul_lcm, Nat.mul_comm (k.gcd l)]
    exact Nat.mul_le_mul hs hg
  have hbb : (B+1)^2 ≤ k*l := by simpa only [sq] using Nat.mul_le_mul hk hl
  refine ⟨hbb.trans hkl, ?_⟩
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rcases le_total k l with h | h
  · rw [max_eq_right h, Nat.mul_comm]
    exact (Nat.mul_le_mul_right l hk).trans hkl
  · rw [max_eq_left h]
    exact (Nat.mul_le_mul_left k hl).trans hkl

theorem regime2_count_zero_before_period {N a h V W R : ℕ}
    (hR : R*⌊(N : ℝ)^(1/20000 : ℝ)⌋₊ < (⌊(N : ℝ)^(3/100 : ℝ)⌋₊+1)^2) :
    frozenMomentRegime2 N a h V W R = 0 := by
  unfold frozenMomentRegime2 frozenMoment
  apply (totalForm_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (F' := fun _ _ _ _ _ => 0) ?_).trans
  swap
  · intro q t k l I _ _ hg
    unfold regime2CountAt
    split_ifs with h
    · have hnot : ¬k.lcm l ≤ R :=
        fun hs => (regime2_period_support h.1 h.2 hg hs).1.not_gt hR
      simp only [countAt, F_AA_count, hnot, false_and, ite_false]
    · rfl
  · unfold totalForm; simp only [mul_zero, sum_const_zero]

theorem regime2_real_support {N k l R : ℕ} (hN : 1 ≤ N)
    (hk : ⌊(N : ℝ)^(3/100 : ℝ)⌋₊ < k) (hl : ⌊(N : ℝ)^(3/100 : ℝ)⌋₊ < l)
    (hg : k.gcd l ≤ ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊) (hs : k.lcm l ≤ R)
    (hR : (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ)) :
    (N : ℝ)^(1199/20000 : ℝ) < R ∧
      (max k l : ℝ) < (N : ℝ)^(9601/20000 : ℝ) ∧
      (k : ℝ)*(l : ℝ) ≤ (R : ℝ)*(N : ℝ)^(1/20000 : ℝ) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' := (Nat.floor_lt (by positivity)).mp hk
  have hl' := (Nat.floor_lt (by positivity)).mp hl
  have hkp : (0 : ℝ) < k := (Real.rpow_pos_of_pos hp _).trans hk'
  have hlp : (0 : ℝ) < l := (Real.rpow_pos_of_pos hp _).trans hl'
  have hg' : (k.gcd l : ℝ) ≤ (N : ℝ)^(1/20000 : ℝ) :=
    (by exact_mod_cast hg : (k.gcd l : ℝ) ≤ (⌊(N : ℝ)^(1/20000 : ℝ)⌋₊ : ℕ)).trans
      (Nat.floor_le (by positivity))
  have hkl : (k : ℝ)*(l : ℝ) ≤ (R : ℝ)*(N : ℝ)^(1/20000 : ℝ) := by
    calc
      _ = (k.lcm l : ℝ)*(k.gcd l : ℝ) := by exact_mod_cast (Nat.lcm_mul_gcd k l).symm
      _ ≤ _ := mul_le_mul (by exact_mod_cast hs) hg' (by positivity) (by positivity)
  refine ⟨?_, ?_, hkl⟩
  · apply lt_of_mul_lt_mul_right (a := (N : ℝ)^(1/20000 : ℝ)) _ (by positivity)
    apply lt_of_lt_of_le _ hkl
    have he : (N : ℝ)^(1199/20000 : ℝ)*(N : ℝ)^(1/20000 : ℝ) =
        (N : ℝ)^(3/100 : ℝ)*(N : ℝ)^(3/100 : ℝ) := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
    rw [he]
    exact mul_lt_mul_of_pos hk' hl' (by positivity) (by positivity)
  · apply lt_of_mul_lt_mul_right (a := (N : ℝ)^(3/100 : ℝ)) _ (by positivity)
    calc
      max (k : ℝ) l*(N : ℝ)^(3/100 : ℝ) < (k : ℝ)*(l : ℝ) := by
        rcases le_total (k : ℝ) l with h | h
        · rw [max_eq_right h, mul_comm (k : ℝ)]
          exact mul_lt_mul_of_pos_left hk' (by positivity)
        · rw [max_eq_left h]
          exact mul_lt_mul_of_pos_left hl' (by positivity)
      _ ≤ _ := hkl
      _ ≤ (N : ℝ)^(51/100 : ℝ)*(N : ℝ)^(1/20000 : ℝ) :=
        mul_le_mul_of_nonneg_right hR (by positivity)
      _ = _ := by rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num

theorem regime2_zero_of_short_R {N a h V W R : ℕ} (hN : 1 ≤ N)
    (hR : (R : ℝ) ≤ (N : ℝ)^(1199/20000 : ℝ)) :
    frozenMomentRegime2 N a h V W R = 0 := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  apply regime2_count_zero_before_period
  let B := ⌊(N : ℝ)^(3/100 : ℝ)⌋₊
  have hB := Nat.lt_floor_add_one ((N : ℝ)^(3/100 : ℝ))
  have he : (N : ℝ)^(1199/20000 : ℝ)*(N : ℝ)^(1/20000 : ℝ) =
      ((N : ℝ)^(3/100 : ℝ))^2 := by
    rw [sq, ← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
  have hle := mul_le_mul hR (Nat.floor_le (by positivity : 0 ≤ (N : ℝ)^(1/20000 : ℝ)))
    (Nat.cast_nonneg _) (by positivity)
  rw [he] at hle
  exact_mod_cast hle.trans_lt (pow_lt_pow_left₀ hB (by positivity) (by decide : 2 ≠ 0))

/-- The two primitive mean-square factors on the active support, before divisor or
logarithmic losses. The normalization is the square of the one after the interval bound. -/
theorem regime2_sieve_factor {N k l R : ℕ} (hN : 1 ≤ N)
    (hk : ⌊(N : ℝ)^(3/100 : ℝ)⌋₊ < k) (hl : ⌊(N : ℝ)^(3/100 : ℝ)⌋₊ < l)
    (hg : k.gcd l ≤ ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊) (hs : k.lcm l ≤ R)
    (hR : (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ)) :
    let X := (N : ℝ)/R
    (X+(k : ℝ)^2)*(X+(l : ℝ)^2) ≤ 4*X^2*R*(N : ℝ)^(-(399/10000 : ℝ)) := by
  intro X
  let Z := (N : ℝ)^(-(399/10000 : ℝ))
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  obtain ⟨hlow,hmax,hkl⟩ := regime2_real_support hN hk hl hg hs hR
  have hr : (0 : ℝ) < R := (Real.rpow_pos_of_pos hp _).trans hlow
  have hx : 0 < X := div_pos hp hr
  have hz : 0 ≤ Z := Real.rpow_nonneg hp.le _
  have hid : X*(R : ℝ) = N := div_mul_cancel₀ _ hr.ne'
  have h1 : 1 ≤ (R : ℝ)*Z := by
    calc
      (1 : ℝ) ≤ (N : ℝ)^(1199/20000-399/10000 : ℝ) := Real.one_le_rpow hn (by norm_num)
      _ = (N : ℝ)^(1199/20000 : ℝ)*Z := by dsimp [Z]; rw [← Real.rpow_add hp]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hlow.le hz
  have hmax2 : (max (k : ℝ) l)^2 ≤ (N : ℝ)*Z := by
    apply (pow_le_pow_left₀ (by positivity) hmax.le 2).trans_eq
    rw [sq, ← Real.rpow_add hp]
    dsimp only [Z]
    conv_rhs => lhs; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hp]; norm_num
  have hcross (u : ℝ) (hu : 0 ≤ u) (hum : u ≤ max (k : ℝ) l) :
      X*u^2 ≤ X^2*(R : ℝ)*Z := by
    calc
      _ ≤ X*((N : ℝ)*Z) := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hu hum 2).trans hmax2) hx.le
      _ = _ := by rw [← hid]; ring
  have hp3 : ((R : ℝ)*(N : ℝ)^(1/20000 : ℝ))^2*(R : ℝ) ≤ (N : ℝ)^2*Z := by
    calc
      _ ≤ ((N : ℝ)^(51/100 : ℝ)*(N : ℝ)^(1/20000 : ℝ))^2*(N : ℝ)^(51/100 : ℝ) := by gcongr
      _ = (N : ℝ)^(15301/10000 : ℝ) := by
        rw [sq, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
      _ ≤ (N : ℝ)^(2-399/10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
      _ = _ := by dsimp [Z]; rw [← Real.rpow_two, ← Real.rpow_add hp]; rfl
  have hprod : (k : ℝ)^2*(l : ℝ)^2 ≤ X^2*(R : ℝ)*Z := by
    apply le_of_mul_le_mul_right (a := (R : ℝ)) _ hr
    calc
      _ = ((k : ℝ)*(l : ℝ))^2*(R : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkl 2) hr.le
      _ ≤ _ := hp3
      _ = _ := by rw [← hid]; ring
  have hx2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg X)
  change _ ≤ 4*X^2*R*Z
  linarith only [hx2, hcross k (Nat.cast_nonneg _) (le_max_left ..),
    hcross l (Nat.cast_nonneg _) (le_max_right ..), hprod]

private theorem congruence_character_sum {m : ℕ} [NeZero m] (N b : ℕ)
    (hc : N.Coprime m) :
    (∑ χ : DirichletCharacter ℂ m, χ (N : ZMod m)⁻¹ * χ (b : ZMod m)) =
      if b % m = N % m then (m.totient : ℂ) else 0 := by
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime N m).mpr hc)]
  simp only [ZMod.natCast_eq_natCast_iff', eq_comm (a := N % m)]

def rowChar {m : ℕ} (N c : ℕ) (χ : DirichletCharacter ℂ m) : ℂ :=
  χ (N : ZMod m)⁻¹ * χ (c : ZMod m)

/-- Reindex by the residue of the counted variable. In particular this identity
continues to hold for outer indices that do not give a unit coefficient or a compatible pair. -/
theorem countAt_simultaneous_all {N a q t D k l R : ℕ} (I : Finset ℕ)
    (hk : 0 < k) (hl : 0 < l) :
    countAt N a q t D k l R I =
      if k.lcm l ≤ R ∧ R < k.lcm l*⌊(N : ℝ)^(1/100000 : ℝ)⌋₊ then
        ((I.filter (fun r => r.Coprime D ∧ (a*q*r) % k = N % k ∧
          (a*t*r) % l = N % l)).card : ℝ) else 0 := by
  let s := k.lcm l
  let T := crtRoots N a q t k l
  let S := I.filter (fun r => r.Coprime D)
  have hs : 0 < s := Nat.lcm_pos hk hl
  have ht (r : ℕ) : r % s ∈ T ↔ (a*q*r) % k = N % k ∧ (a*t*r) % l = N % l := by
    have h₁ := ((Nat.mod_modEq r s).of_dvd (Nat.dvd_lcm_left k l)).mul_left (a*q)
    have h₂ := ((Nat.mod_modEq r s).of_dvd (Nat.dvd_lcm_right k l)).mul_left (a*t)
    change (r % s ∈ (range s).filter _) ↔ _
    simp only [mem_filter, mem_range, Nat.mod_lt _ hs, true_and]
    rw [show (a*q*(r % s)) % k = (a*q*r) % k from h₁,
      show (a*t*(r % s)) % l = (a*t*r) % l from h₂]
  unfold countAt F_AA_count
  split_ifs
  · exact_mod_cast (calc
      (∑ b ∈ T, (I.filter (fun r => r.Coprime D ∧ r % s = b % s)).card) =
          ∑ b ∈ T, (S.filter (fun r => r % s = b)).card := by
            refine sum_congr rfl fun b hb => ?_
            rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)]
            simp only [S, filter_filter]
      _ = _ := sum_card_fiberwise_eq_card_filter S T (fun r => r % s)
      _ = (I.filter (fun r => r.Coprime D ∧ (a*q*r) % k = N % k ∧
          (a*t*r) % l = N % l)).card := by simp only [S, filter_filter, ht])
  · rfl

/-- Orthogonality on the two original moduli; no coprimality between them is needed. -/
theorem countAt_character_identity {N a q t D k l R : ℕ} (I : Finset ℕ)
    [NeZero k] [NeZero l] (hkN : N.Coprime k) (hlN : N.Coprime l)
    (hs : k.lcm l ≤ R ∧ R < k.lcm l*⌊(N : ℝ)^(1/100000 : ℝ)⌋₊) :
    (k.totient : ℂ)*(l.totient : ℂ)*(countAt N a q t D k l R I : ℂ) =
      ∑ χ : DirichletCharacter ℂ k, ∑ ψ : DirichletCharacter ℂ l,
        rowChar N (a*q) χ * rowChar N (a*t) ψ *
          ∑ r ∈ I.filter (fun r => r.Coprime D), χ (r : ZMod k)*ψ (r : ZMod l) := by
  classical
  rw [countAt_simultaneous_all I (NeZero.pos _) (NeZero.pos _), ite_eq_left hs]
  let S := I.filter (fun r => r.Coprime D)
  let P := fun r : ℕ => (a*q*r) % k = N % k
  let T := fun r : ℕ => (a*t*r) % l = N % l
  have hset : I.filter (fun r => r.Coprime D ∧ P r ∧ T r) = S.filter (fun r => P r ∧ T r) := by
    ext r; simp only [S, mem_filter, and_assoc]
  change _ * _ * (((I.filter (fun r => r.Coprime D ∧ P r ∧ T r)).card : ℝ) : ℂ) = _
  rw [hset, Complex.ofReal_natCast, mul_comm _ (((S.filter (fun r => P r ∧ T r)).card : ℕ) : ℂ),
    ← nsmul_eq_mul, ← sum_const, sum_filter]
  simp_rw [mul_sum]
  conv_rhs => enter [2, χ]; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  have hχ := congruence_character_sum (m := k) N (a*q*r) hkN
  have hψ := congruence_character_sum (m := l) N (a*t*r) hlN
  dsimp only [rowChar]
  simp only [Nat.cast_mul, map_mul] at hχ hψ
  have eqprod := congrArg₂ (· * ·) hχ hψ
  simp only [sum_mul, mul_sum] at eqprod
  rw [sum_comm] at eqprod
  calc
    _ = (if P r then (k.totient : ℂ) else 0)*(if T r then (l.totient : ℂ) else 0) := by
      by_cases hp : P r <;> by_cases ht : T r <;> simp only [hp, ht, and_self,
        false_and, and_false, ite_true, ite_false, mul_zero, zero_mul]
    _ = _ := eqprod.symm.trans (sum_congr rfl fun χ _ => sum_congr rfl fun ψ _ => by
      simp only [Nat.cast_mul, map_mul]; ring)

def periodChar {k l : ℕ} (χ : DirichletCharacter ℂ k) (ψ : DirichletCharacter ℂ l) :
    DirichletCharacter ℂ (k.lcm l) :=
  χ.changeLevel (Nat.dvd_lcm_left k l) * ψ.changeLevel (Nat.dvd_lcm_right k l)

theorem periodChar_apply {k l : ℕ} (χ : DirichletCharacter ℂ k) (ψ : DirichletCharacter ℂ l)
    (r : ℕ) :
    periodChar χ ψ (r : ZMod (k.lcm l)) = χ (r : ZMod k)*ψ (r : ZMod l) := by
  by_cases h : r.Coprime (k.lcm l)
  · have hh := Nat.isCoprime_iff_coprime.mpr h
    rw [periodChar, MulChar.mul_apply]
    simpa only [Int.cast_natCast] using congrArg₂ (· * ·) (χ.changeLevel_eq_cast_of_dvd' (Nat.dvd_lcm_left k l) hh)
      (ψ.changeLevel_eq_cast_of_dvd' (Nat.dvd_lcm_right k l) hh)
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime r (k.lcm l)).mp h)]
    by_cases hk : r.Coprime k
    · have hl : ¬r.Coprime l :=
        fun hl => h ((hk.mul_right hl).coprime_dvd_right (Nat.lcm_dvd_mul k l))
      rw [MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime r l).mp hl), mul_zero]
    · rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime r k).mp hk), zero_mul]

private theorem sum_char_multiples {s : ℕ} (χ : DirichletCharacter ℂ s)
    (A B d : ℕ) (hd : 0 < d) :
    (∑ r ∈ (Ioc A B).filter (fun r => d ∣ r), χ (r : ZMod s)) =
      χ (d : ZMod s)*∑ n ∈ Ioc (A/d) (B/d), χ (n : ZMod s) := by
  rw [mul_sum]
  symm
  apply sum_bij (fun n _ => n*d)
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hl,
      (Nat.le_div_iff_mul_le hd).mp hu⟩,dvd_mul_left d n⟩
  · intro n _ m _ h; exact Nat.eq_of_mul_eq_mul_right hd h
  · intro r hr
    obtain ⟨hr,⟨n,rfl⟩⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    rw [Nat.mul_comm d n] at hl hu
    exact ⟨n, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr hl,
      (Nat.le_div_iff_mul_le hd).mpr hu⟩, Nat.mul_comm n d⟩
  · intro n _; rw [Nat.cast_mul, map_mul, mul_comm]

/-- Removing the coprimality restriction from an interval costs one divisor count,
not the square root of the modulus of that restriction. -/
theorem coprime_period_pv :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) [NeZero s] (χ : DirichletCharacter ℂ s), χ ≠ 1 →
      ∀ D A B : ℕ, 1 ≤ D →
      ‖∑ r ∈ (Ioc A B).filter (fun r => r.Coprime D), χ (r : ZMod s)‖ ≤
        (D.divisors.card : ℝ)*(C*Real.sqrt (s : ℝ)*Real.log (2*(s : ℝ))) := by
  obtain ⟨C,hC,hpv⟩ :=
    Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.polya_vinogradov
  refine ⟨C,hC,?_⟩
  intro s _ χ hχ D A B hD
  let Z := C*Real.sqrt (s : ℝ)*Real.log (2*(s : ℝ))
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2*s by linarith)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hinterval (L U : ℕ) : ‖∑ n ∈ Ioc L U, χ (n : ZMod s)‖ ≤ Z := by
    by_cases h : L ≤ U
    · have he : Ioc L U = Icc (L+1) (L+(U-L)) := by ext n; simp only [mem_Ioc,mem_Icc]; omega
      rw [he]; exact hpv s χ hχ L (U-L)
    · rw [Ioc_eq_empty_of_le (by omega), sum_empty, norm_zero]; exact hZ
  have he (r : ℕ) : (if r.Coprime D then (1 : ℂ) else 0) =
      ∑ d ∈ D.divisors, if d ∣ r then (ArithmeticFunction.moebius d : ℂ) else 0 := by
    have h := congrArg Complex.ofReal (coprime_indicator_sum_moebius r D hD)
    simpa only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_sum,
      Complex.ofReal_intCast] using h
  have hid : (∑ r ∈ (Ioc A B).filter (fun r => r.Coprime D), χ (r : ZMod s)) =
      ∑ d ∈ D.divisors, (ArithmeticFunction.moebius d : ℂ)*χ (d : ZMod s)*
        ∑ n ∈ Ioc (A/d) (B/d), χ (n : ZMod s) := by
    rw [sum_filter]
    calc
      _ = ∑ r ∈ Ioc A B, (if r.Coprime D then (1 : ℂ) else 0)*χ (r : ZMod s) := by
        simp only [ite_mul, one_mul, zero_mul]
      _ = _ := by
        simp_rw [he, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun d hd => ?_
        simp only [ite_mul, zero_mul, ← sum_filter, ← mul_sum,
          sum_char_multiples χ A B d (Nat.pos_of_mem_divisors hd), mul_assoc]
  rw [hid]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ D.divisors, Z := by
      refine sum_le_sum fun d _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_intCast]
      have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hfac := mul_le_mul hμ (DirichletCharacter.norm_le_one χ (d : ZMod s))
        (norm_nonneg _) zero_le_one
      simpa only [one_mul] using mul_le_mul hfac (hinterval (A/d) (B/d)) (norm_nonneg _) (by norm_num)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem periodChar_principal_sum {k l D : ℕ} (χ : DirichletCharacter ℂ k)
    (ψ : DirichletCharacter ℂ l) (h : periodChar χ ψ = 1) (I : Finset ℕ) :
    (∑ r ∈ I.filter (fun r => r.Coprime D), χ (r : ZMod k)*ψ (r : ZMod l)) =
      ((I.filter (fun r => r.Coprime (D*(k.lcm l)))).card : ℂ) := by
  have he (r : ℕ) : χ (r : ZMod k)*ψ (r : ZMod l) =
      if r.Coprime (k.lcm l) then (1 : ℂ) else 0 := by
    rw [← periodChar_apply, h]
    split_ifs with h'
    · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr h')
    · exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime ..).mp h')
  simp_rw [he]
  rw [← sum_filter, filter_filter]
  simp only [← Nat.coprime_mul_iff_right, sum_const, nsmul_eq_mul, mul_one]

theorem periodChar_principal_iff {k l : ℕ} [NeZero k] [NeZero l]
    (χ : DirichletCharacter ℂ k) (ψ : DirichletCharacter ℂ l) :
    periodChar χ ψ = 1 ↔ ∃ ξ : DirichletCharacter ℂ (k.gcd l),
      χ = ξ.changeLevel (Nat.gcd_dvd_left k l) ∧
      ψ = (ξ⁻¹).changeLevel (Nat.gcd_dvd_right k l) := by
  let s := k.lcm l
  let : NeZero s := ⟨(Nat.lcm_pos (NeZero.pos _) (NeZero.pos _)).ne'⟩
  let L := Nat.dvd_lcm_left k l
  let R := Nat.dvd_lcm_right k l
  let D := Nat.lcm_dvd_mul k l
  constructor
  · intro h
    have he : χ.changeLevel L = (ψ.changeLevel R)⁻¹ := by
      apply mul_right_cancel (b := ψ.changeLevel R)
      rw [inv_mul_cancel]; exact h
    have he' : χ.changeLevel (dvd_mul_right k l) = (ψ⁻¹).changeLevel (dvd_mul_left l k) := by
      rw [χ.changeLevel_trans L D, (ψ⁻¹).changeLevel_trans R D, map_inv, he]
    obtain ⟨hd,ξ,hξ⟩ := χ.factorsThrough_gcd (ψ⁻¹) he'
    refine ⟨ξ, hξ, ?_⟩
    apply DirichletCharacter.changeLevel_injective R
    rw [← DirichletCharacter.changeLevel_trans, map_inv]
    rw [hξ, ← DirichletCharacter.changeLevel_trans] at he
    rw [he, inv_inv]
  · rintro ⟨ξ,rfl,rfl⟩
    rw [periodChar, ← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans,
      map_inv, mul_inv_cancel]

theorem principal_period_discrepancy {D s : ℕ} (L U : ℕ) (hD : 0 < D) (hs : 0 < s)
    (hc : D.Coprime s) :
    |(((Ico L U).filter (fun r => r.Coprime (D*s))).card : ℝ)/(s.totient : ℝ) -
        (((Ico L U).card : ℝ)*(D.totient : ℝ))/((D : ℝ)*(s : ℝ))| ≤
      ((D*s).divisors.card : ℝ)*(s.divisors.card : ℝ)/(s : ℝ) := by
  have hφ := Nat.totient_pos.mpr hs
  have hf : (0 : ℝ) < s.totient := by exact_mod_cast hφ
  have h := abs_coprime_mod_discrepancy_Ico_le L U (D*s) 1 0 (Nat.mul_pos hD hs)
    (by decide) (Nat.coprime_one_left _)
  simp only [Nat.mod_one, and_true, Nat.cast_one, mul_one, Nat.totient_mul hc, Nat.cast_mul] at h
  have he : s ≤ s.divisors.card*s.totient := by
    calc
      s = ∑ n ∈ s.divisors, n.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _n ∈ s.divisors, s.totient := sum_le_sum fun n hn =>
        Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hn))
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
  have hrate : 1/(s.totient : ℝ) ≤ (s.divisors.card : ℝ)/(s : ℝ) := by
    rw [div_le_div_iff₀ hf (by exact_mod_cast hs), one_mul]; exact_mod_cast he
  let A : ℝ := ((Ico L U).filter (fun r => r.Coprime (D*s))).card
  let B : ℝ := (Ico L U).card
  change |A/(s.totient : ℝ)-B*D.totient/((D : ℝ)*s)| ≤ _
  have heq : A/(s.totient : ℝ)-B*D.totient/((D : ℝ)*s) =
      (A-B*((D.totient : ℝ)*s.totient)/((D : ℝ)*s))/s.totient := by
    field_simp
  rw [heq, abs_div, abs_of_pos hf]
  calc
    _ ≤ ((D*s).divisors.card : ℝ)/s.totient := div_le_div_of_nonneg_right h hf.le
    _ = ((D*s).divisors.card : ℝ)*(1/(s.totient : ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg (D*s).divisors.card)).trans_eq
      (mul_div_assoc' ..)

open Conjectures.Goldbach.MultiplicativeLargeSieve_aux

def primitiveBlockMass (c : ℕ → ℂ) (M L K : ℕ) : ℝ :=
  ∑ q ∈ Ioc K (2*K), (∑ χ ∈ primChars q, ‖charSum c M L q χ‖)/(q.totient : ℝ)

private theorem primitive_slice_sq (c : ℕ → ℂ) (M L Q : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 Q) (hsize : ∀ q ∈ S, S.card ≤ q) :
    (∑ q ∈ S, (∑ χ ∈ primChars q, ‖charSum c M L q χ‖)/(q.totient : ℝ))^2 ≤
      (Real.pi*(L : ℝ)+(Q : ℝ)^2)*∑ n ∈ Ico M (M+L), ‖c n‖^2 := by
  classical
  let A := fun q : ℕ => ∑ χ ∈ primChars q, ‖charSum c M L q χ‖
  let E := fun q : ℕ => ∑ χ ∈ primChars q, ‖charSum c M L q χ‖^2
  have hE (q : ℕ) : 0 ≤ E q := sum_nonneg fun χ _ => sq_nonneg _
  have hrow (q : ℕ) (hq : q ∈ S) :
      (S.card : ℝ)*(A q/(q.totient : ℝ))^2 ≤ ((q : ℝ)/q.totient)*E q := by
    have hK := (mem_Icc.mp (hS hq)).1
    let : NeZero q := ⟨by omega⟩
    have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    have hcard : ((primChars q).card : ℝ) ≤ q.totient := by
      exact_mod_cast (card_le_univ (primChars q)).trans_eq
        ((Nat.card_eq_fintype_card (α := DirichletCharacter ℂ q)).symm.trans
          (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q))
    have hh := sum_mul_sq_le_sq_mul_sq (primChars q) (fun _ => (1 : ℝ))
      (fun χ => ‖charSum c M L q χ‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hh
    have hsq : (A q)^2 ≤ (q.totient : ℝ)*E q := hh.trans (mul_le_mul_of_nonneg_right hcard (hE q))
    rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hp) hp]
    have hh' := mul_le_mul (by exact_mod_cast hsize q hq : (S.card : ℝ) ≤ q) hsq (sq_nonneg _) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right hh' hp.le).trans_eq (by ring)
  have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun q => A q/(q.totient : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, mul_sum] at hh
  have hlarge := Conjectures.Goldbach.MultiplicativeLargeSieve M L Q c
  have hfull : (∑ q ∈ Icc 1 Q, ((q : ℝ)/q.totient)*E q) ≤ _ :=
    (sum_range_add_one Q (fun q => ((q : ℝ)/q.totient)*E q)) ▸
      (by simpa only [E,primChars,charSum,sum_filter,Nat.cast_add,Nat.cast_one] using hlarge :
        (∑ q ∈ range Q, (((q+1 : ℕ) : ℝ)/(q+1).totient)*E (q+1)) ≤
          (Real.pi*(L : ℝ)+(Q : ℝ)^2)*∑ n ∈ Ico M (M+L), ‖c n‖^2)
  apply hh.trans ((sum_le_sum hrow).trans (le_trans _ hfull))
  exact sum_le_sum_of_subset_of_nonneg hS fun q _ _ => mul_nonneg (by positivity) (hE q)

theorem primitiveBlockMass_sq (c : ℕ → ℂ) (M L K : ℕ) :
    (primitiveBlockMass c M L K)^2 ≤
      (Real.pi*(L : ℝ)+((2*K : ℕ) : ℝ)^2)*∑ n ∈ Ico M (M+L), ‖c n‖^2 := by
  apply primitive_slice_sq
  · intro q hq; obtain ⟨hl,hu⟩ := mem_Ioc.mp hq; exact mem_Icc.mpr ⟨by omega,hu⟩
  · intro q hq; have h := (mem_Ioc.mp hq).1; rw [Nat.card_Ioc]; omega

abbrev CharMode := (k : ℕ) × DirichletCharacter ℂ k

def primitiveModes (K : ℕ) : Finset CharMode := (Ioc K (2*K)).sigma primChars

def modeValue (c : ℕ → ℂ) (M L : ℕ) (u : CharMode) : ℂ :=
  charSum c M L u.1 u.2/(u.1.totient : ℂ)

private theorem modes_l1 (c : ℕ → ℂ) (M L K : ℕ) :
    ∑ u ∈ primitiveModes K, ‖modeValue c M L u‖ = primitiveBlockMass c M L K := by
  rw [primitiveModes, sum_sigma, primitiveBlockMass]
  simp only [modeValue, norm_div, Complex.norm_natCast, sum_div]

def periodBlock (D R : ℕ) (A B : CharMode → CharMode → ℕ) (u v : CharMode) : ℂ := by
  classical
  exact if u.1.lcm v.1 ≤ R ∧ periodChar u.2 v.2 ≠ 1 then
    ∑ r ∈ (Ioc (A u v) (B u v)).filter (fun r => r.Coprime D),
      u.2 (r : ZMod u.1)*v.2 (r : ZMod v.1)
  else 0

private theorem period_block_l1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (D R : ℕ) (S T : Finset CharMode) (v₁ v₂ : CharMode → ℂ)
      (A B : CharMode → CharMode → ℕ) (mask : CharMode → CharMode → ℂ),
      0 < D → 0 < R → (∀ u ∈ S, 0 < u.1) → (∀ v ∈ T, 0 < v.1) →
      (∀ u ∈ S, ∀ v ∈ T, ‖mask u v‖ ≤ 1) →
      ‖∑ u ∈ S, ∑ v ∈ T, v₁ u * v₂ v * (mask u v * periodBlock D R A B u v)‖ ≤
        ((D.divisors.card : ℝ)*(C*Real.sqrt (R : ℝ)*Real.log (2*(R : ℝ)))) *
        (∑ u ∈ S, ‖v₁ u‖) * ∑ v ∈ T, ‖v₂ v‖ := by
  obtain ⟨C,hC,hpv⟩ := coprime_period_pv
  refine ⟨C,hC,?_⟩
  intro D R S T v₁ v₂ A B mask hD hR hS hT hmask
  let Z := (D.divisors.card : ℝ)*(C*Real.sqrt (R : ℝ)*Real.log (2*(R : ℝ)))
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hlogR := Real.log_nonneg (show (1 : ℝ) ≤ 2*R by linarith)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hb (u : CharMode) (hu : u ∈ S) (v : CharMode) (hv : v ∈ T) :
      ‖mask u v * periodBlock D R A B u v‖ ≤ Z := by
    have hs := Nat.lcm_pos (hS u hu) (hT v hv)
    let : NeZero (u.1.lcm v.1) := ⟨hs.ne'⟩
    have hs' : (1 : ℝ) ≤ u.1.lcm v.1 := by exact_mod_cast hs
    have hlogs := Real.log_nonneg (show (1 : ℝ) ≤ 2*(u.1.lcm v.1 : ℝ) by linarith)
    rw [norm_mul]
    apply (mul_le_mul (hmask u hu v hv) _ (norm_nonneg _) zero_le_one).trans_eq (one_mul Z)
    unfold periodBlock
    split_ifs with h
    · simp_rw [← periodChar_apply]
      apply (hpv _ _ h.2 D (A u v) (B u v) hD).trans
      have hsu : (u.1.lcm v.1 : ℝ) ≤ R := by exact_mod_cast h.1
      dsimp only [Z]
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsu) hC.le)
        (Real.log_le_log (by positivity) (by linarith)) hlogs (by positivity)) (Nat.cast_nonneg _)
    · rw [norm_zero]; exact hZ
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ u ∈ S, ∑ v ∈ T, (Z*‖v₁ u‖)*‖v₂ v‖ := by
      refine sum_le_sum fun u hu => (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
      rw [norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hb u hu v hv) (by positivity)).trans_eq (by ring)
    _ = _ := by simp_rw [← mul_sum, ← sum_mul, ← mul_sum]; rfl

def allModes (K : ℕ) : Finset CharMode := (Ioc K (2*K)).sigma (fun _ => univ)

private def trimCoef (c : ℕ → ℂ) (e n : ℕ) : ℂ := if n.Coprime e then c n else 0

private theorem charSum_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (c : ℕ → ℂ) (M L : ℕ) :
    charSum c M L q χ =
      charSum (trimCoef c (q/χ.conductor)) M L χ.conductor χ.primitiveCharacter := by
  have hd := χ.conductor_dvd_level
  have he := Nat.div_dvd_of_dvd hd
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n.Coprime q
  · have hh := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
    simp only [Int.cast_natCast] at hh
    rw [trimCoef, ite_eq_left (h.coprime_dvd_right he), hh]
  · rw [MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime n q).mp h), mul_zero, trimCoef]
    split_ifs with h'
    · have hnot : ¬n.Coprime χ.conductor := fun h'' => h (Nat.mul_div_cancel' hd ▸ h''.mul_right h')
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime ..).mp hnot), mul_zero]
    · rw [zero_mul]

private abbrev ModeCover := (_e : ℕ) × CharMode

private def peelMode (u : CharMode) : ModeCover :=
  ⟨u.1/u.2.conductor,⟨u.2.conductor,u.2.primitiveCharacter⟩⟩

private def inflateMode (k : ℕ) (u : CharMode) : DirichletCharacter ℂ k :=
  if h : u.1 ∣ k then u.2.changeLevel h else 1

private theorem peelMode_injective : Function.Injective peelMode := by
  rintro ⟨k,χ⟩ ⟨l,ψ⟩ h
  have he : k/χ.conductor = l/ψ.conductor := congrArg Sigma.fst h
  have hd : χ.conductor = ψ.conductor := congrArg (fun p : ModeCover => p.2.1) h
  have hkl : k = l := by
    calc
      k = χ.conductor*(k/χ.conductor) := (Nat.mul_div_cancel' χ.conductor_dvd_level).symm
      _ = ψ.conductor*(l/ψ.conductor) := congrArg₂ (· * ·) hd he
      _ = l := Nat.mul_div_cancel' ψ.conductor_dvd_level
  subst l
  have hc := congrArg (fun p : ModeCover => inflateMode k p.2) h
  dsimp only [peelMode, inflateMode] at hc
  rw [dite_eq_left χ.conductor_dvd_level, dite_eq_left ψ.conductor_dvd_level,
    χ.changeLevel_primitiveCharacter, ψ.changeLevel_primitiveCharacter] at hc
  rw [hc]

/-- Every imprimitive character is counted once, at its conductor and complementary
level. The extra cost is a harmonic sum of reciprocal totients, not a factor of the level. -/
theorem allModes_l1 (c : ℕ → ℂ) (M L K : ℕ) :
    (∑ u ∈ allModes K, ‖modeValue c M L u‖) ≤
      (∑ e ∈ Icc 1 (2*K), 1/(e.totient : ℝ)) *
        Real.sqrt ((Real.pi*L+((2*K : ℕ) : ℝ)^2)*∑ n ∈ Ico M (M+L), ‖c n‖^2) := by
  classical
  let S := fun e => Ioc (K/e) ((2*K)/e)
  let V := fun e => (S e).sigma primChars
  let T := (Icc 1 (2*K)).sigma V
  let w := fun p : ModeCover => ‖modeValue (trimCoef c p.1) M L p.2‖/(p.1.totient : ℝ)
  let E := (Real.pi*L+((2*K : ℕ) : ℝ)^2)*∑ n ∈ Ico M (M+L), ‖c n‖^2
  have hsub : (allModes K).image peelMode ⊆ T := by
    intro p hp
    obtain ⟨⟨q,χ⟩,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨hq,hQ⟩ := mem_Ioc.mp (mem_sigma.mp hu).1
    let : NeZero q := ⟨((Nat.zero_le K).trans_lt (show K < q from hq)).ne'⟩
    have hd := χ.conductor_dvd_level
    have he := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hd) (Nat.pos_of_ne_zero χ.conductor_ne_zero)
    have hmul := Nat.mul_div_cancel' hd
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨he,(Nat.div_le_self q _).trans hQ⟩,
      mem_sigma.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul he).mpr (hmul.symm ▸ hq),
        (Nat.le_div_iff_mul_le he).mpr (hmul.symm ▸ hQ)⟩,?_⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩
  have hrow (u : CharMode) (hu : u ∈ allModes K) : ‖modeValue c M L u‖ ≤ w (peelMode u) := by
    obtain ⟨q,χ⟩ := u
    have hq := (mem_Ioc.mp (mem_sigma.mp hu).1).1
    let : NeZero q := ⟨((Nat.zero_le K).trans_lt (show K < q from hq)).ne'⟩
    let d := χ.conductor
    let e := q/d
    have hd : 0 < d := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have he : 0 < e := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level) hd
    have hprod : d*e = q := Nat.mul_div_cancel' χ.conductor_dvd_level
    have hφ := Nat.totient_super_multiplicative d e
    rw [hprod] at hφ
    dsimp only [w,peelMode,modeValue]
    rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      charSum_conductor χ, div_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by
      exact_mod_cast Nat.mul_pos (Nat.totient_pos.mpr hd) (Nat.totient_pos.mpr he)) (by exact_mod_cast hφ)
  have hslice (e : ℕ) (he : e ∈ Icc 1 (2*K)) :
      (∑ p ∈ V e, ‖modeValue (trimCoef c e) M L p‖) ≤ Real.sqrt E := by
    have he' := (mem_Icc.mp he).1
    have hhi : (2*K)/e < 2*(K/e+1) := by
      apply (Nat.div_lt_iff_lt_mul he').mpr
      have h := Nat.lt_mul_div_succ K he'
      calc 2*K < 2*(e*(K/e+1)) := Nat.mul_lt_mul_of_pos_left h (by decide)
           _ = _ := by ring
    have hsum := primitive_slice_sq (trimCoef c e) M L (2*K) (S e)
      (fun d hd => mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1,
        (mem_Ioc.mp hd).2.trans (Nat.div_le_self _ _)⟩)
      (fun d hd => by have h := (mem_Ioc.mp hd).1; dsimp [S]; rw [Nat.card_Ioc]; omega)
    apply Real.le_sqrt_of_sq_le
    rw [show V e = (S e).sigma primChars from rfl, sum_sigma]
    simp only [modeValue,norm_div,Complex.norm_natCast]
    simp only [sum_div] at hsum
    apply hsum.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) (by positivity))
    dsimp only [trimCoef]
    split_ifs <;> simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), le_refl, sq_nonneg]
  calc
    _ ≤ ∑ u ∈ allModes K, w (peelMode u) := sum_le_sum hrow
    _ = ∑ p ∈ (allModes K).image peelMode, w p := (sum_image (fun _ _ _ _ h => peelMode_injective h)).symm
    _ ≤ ∑ p ∈ T, w p := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [w]; positivity)
    _ = ∑ e ∈ Icc 1 (2*K), (∑ p ∈ V e, ‖modeValue (trimCoef c e) M L p‖)/(e.totient : ℝ) := by
      rw [show T = (Icc 1 (2*K)).sigma V from rfl, sum_sigma]; simp only [w, sum_div]
    _ ≤ ∑ e ∈ Icc 1 (2*K), (1/(e.totient : ℝ))*Real.sqrt E := sum_le_sum fun e he =>
      (div_le_div_of_nonneg_right (hslice e he) (Nat.cast_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [← sum_mul]

def blockAllowance (K M L : ℕ) (c : ℕ → ℂ) : ℝ :=
  (∑ e ∈ Icc 1 (2*K), 1/(e.totient : ℝ)) *
    Real.sqrt ((Real.pi*L+((2*K : ℕ) : ℝ)^2)*∑ n ∈ Ico M (M+L), ‖c n‖^2)

/-- Simultaneous nonprincipal estimate over all character pairs, including induced
characters. The mask and endpoints may depend on the pair; the coefficient sequences
in the two character sums do not. -/
theorem full_period_block :
    ∃ C : ℝ, 0 < C ∧ ∀ (D R K H M L M' L' : ℕ) (c f : ℕ → ℂ)
      (A B : CharMode → CharMode → ℕ) (mask : CharMode → CharMode → ℂ),
      0 < D → 0 < R → (∀ u ∈ allModes K, ∀ v ∈ allModes H, ‖mask u v‖ ≤ 1) →
      ‖∑ u ∈ allModes K, ∑ v ∈ allModes H, modeValue c M L u *
        modeValue f M' L' v * (mask u v * periodBlock D R A B u v)‖ ≤
        ((D.divisors.card : ℝ)*(C*Real.sqrt (R : ℝ)*Real.log (2*(R : ℝ)))) *
          blockAllowance K M L c * blockAllowance H M' L' f := by
  obtain ⟨C,hC,h⟩ := period_block_l1
  refine ⟨C,hC,?_⟩
  intro D R K H M L M' L' c f A B mask hD hR hm
  have hpos {k : ℕ} (u : CharMode) (hu : u ∈ allModes k) : 0 < u.1 :=
    (Nat.zero_le k).trans_lt (mem_Ioc.mp (mem_sigma.mp hu).1).1
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2*R by linarith)
  apply (h D R _ _ _ _ A B mask hD hR hpos hpos hm).trans
  have hC' : 0 ≤ (D.divisors.card : ℝ)*(C*Real.sqrt (R : ℝ)*Real.log (2*(R : ℝ))) := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left (allModes_l1 c M L K) hC') (allModes_l1 f M' L' H)
    (sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hC' (by dsimp [blockAllowance]; positivity))

def principalPairs (k l : ℕ) : Finset (DirichletCharacter ℂ k × DirichletCharacter ℂ l) := by
  classical
  exact univ.filter (fun p => periodChar p.1 p.2 = 1)

theorem principalPairs_card (k l : ℕ) [NeZero k] [NeZero l] :
    (principalPairs k l).card = (k.gcd l).totient := by
  classical
  let g := k.gcd l
  let : NeZero g := ⟨(Nat.gcd_pos_of_pos_left l (NeZero.pos k)).ne'⟩
  rw [← DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ g,
    Nat.card_eq_fintype_card, ← card_univ]
  symm
  apply card_bij (fun ξ _ => (ξ.changeLevel (Nat.gcd_dvd_left k l),
    (ξ⁻¹).changeLevel (Nat.gcd_dvd_right k l)))
  · intro ξ _
    exact mem_filter.mpr ⟨mem_univ _,(periodChar_principal_iff ..).mpr ⟨ξ,rfl,rfl⟩⟩
  · intro ξ _ η _ he
    exact DirichletCharacter.changeLevel_injective (Nat.gcd_dvd_left k l) (congrArg Prod.fst he)
  · rintro ⟨χ,ψ⟩ h
    obtain ⟨ξ,rfl,rfl⟩ := (periodChar_principal_iff χ ψ).mp (mem_filter.mp h).2
    exact ⟨ξ,mem_univ _,rfl⟩

private theorem rowChar_at_root {N b m c : ℕ} (χ : DirichletCharacter ℂ m)
    (hN : N.Coprime m) (h : c*b ≡ N [MOD m]) :
    rowChar N c χ * χ (b : ZMod m) = 1 := by
  have he := (ZMod.natCast_eq_natCast_iff ..).mpr h
  rw [Nat.cast_mul] at he
  rw [rowChar, mul_assoc, ← map_mul, he, ← map_mul,
    ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr hN), map_one]

theorem principalPairs_exact {N a q t k l D b : ℕ} (I : Finset ℕ) [NeZero k] [NeZero l]
    (hkN : N.Coprime k) (hlN : N.Coprime l) (hb : b ∈ crtRoots N a q t k l) :
    (∑ p ∈ principalPairs k l, rowChar N (a*q) p.1 * rowChar N (a*t) p.2 *
        ∑ r ∈ I.filter (fun r => r.Coprime D), p.1 (r : ZMod k)*p.2 (r : ZMod l)) =
      ((k.gcd l).totient : ℂ)*((I.filter (fun r => r.Coprime (D*(k.lcm l)))).card : ℂ) := by
  classical
  obtain ⟨_,hk,hl⟩ := mem_filter.mp hb
  have hb₁ := (show a*q*b ≡ N [MOD k] from hk).gcd_eq.trans hkN
  have hb₂ := (show a*t*b ≡ N [MOD l] from hl).gcd_eq.trans hlN
  have hbk := (Nat.coprime_mul_iff_left.mp (show (a*q*b).Coprime k from hb₁)).2
  have hbl := (Nat.coprime_mul_iff_left.mp (show (a*t*b).Coprime l from hb₂)).2
  have hbs := (hbk.mul_right hbl).coprime_dvd_right (Nat.lcm_dvd_mul k l)
  rw [← principalPairs_card k l, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun ⟨χ,ψ⟩ h => ?_
  have hc : periodChar χ ψ = 1 := (mem_filter.mp h).2
  have he : χ (b : ZMod k)*ψ (b : ZMod l) = 1 := by
    rw [← periodChar_apply, hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr hbs)]
  have hweight : rowChar N (a*q) χ*rowChar N (a*t) ψ = 1 := by
    calc
      _ = (rowChar N (a*q) χ * χ (b : ZMod k))*(rowChar N (a*t) ψ * ψ (b : ZMod l)) := by
        rw [mul_mul_mul_comm, he, mul_one]
      _ = 1 := by rw [rowChar_at_root χ hkN hk, rowChar_at_root ψ hlN hl, one_mul]
  change rowChar N (a*q) χ*rowChar N (a*t) ψ * _ = _
  rw [hweight, one_mul, periodChar_principal_sum χ ψ hc]

end

end GoldbachDenseDivisors
