import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.Bilinear

/-
Choose the parameters for all sufficiently large degrees. Two transfers each cost three
times the error parameter. The bilinear average costs one more copy.
-/

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

structure Plan.Scope {e : ℝ} (z : Plan e) (n x y r L : ℕ) : Prop where
  hx : 6 ≤ x
  hy : 6 ≤ y
  hxy : z.size*x ≤ y
  hjx : (((z.size*x)^4 + 6 : ℕ):ℝ) ≤ z.u*3^x
  hsx : (z.size*x)^8 ≤ 3^x
  hnx : (z.size*x)^24 ≤ n
  hjy : (((z.size*y)^4 + 6 : ℕ):ℝ) ≤ z.u*3^y
  hsy : (z.size*y)^8 ≤ 3^y
  hny : (z.size*y)^24 ≤ n
  small : r ≤ x
  ranges : ∀ k l : ℕ, x ≤ k → k < z.size*x → y ≤ l → l < z.size*y →
    RangeOK (n+k+l) l r L
  final : ∀ k l : ℕ, x ≤ k → k < z.size*x → y ≤ l → l < z.size*y →
    2 * ((3:ℝ)^r)⁻¹ ≤ (e * (1/(2*(k:ℝ))) * (1/(2*(l:ℝ))))^2

end

end F3Chowla

end

namespace F3Chowla.Plan

noncomputable section

namespace Scale


theorem prod {a b x y z : ℕ} (ha : a ≤ 3^x) (hb : b ≤ 3^y)
    (h : x+y ≤ z) : a*b ≤ 3^z := by
  apply (Nat.mul_le_mul ha hb).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

theorem power {a p x z : ℕ} (ha : a ≤ 3^x) (h : x*p ≤ z) : a^p ≤ 3^z := by
  apply (Nat.pow_le_pow_left ha p).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

theorem triple {a b c x z : ℕ} (ha : a ≤ 3^x) (hb : b ≤ 3^x) (hc : c ≤ 3^x)
    (h : x+1 ≤ z) : a+b+c ≤ 3^z := by
  apply le_trans (b := 3^(x+1))
  · rw [pow_succ]
    omega
  exact Nat.pow_le_pow_right (by decide) h

theorem small {t : ℕ} (ht : 1020 ≤ 3^t) : 1020*t ≤ 3^(2*t) := by
  apply prod ht (Nat.lt_pow_self (by decide : 1 < 3) (n := t)).le
  omega

theorem positive {t : ℕ} (ht : 1020 ≤ 3^t) : 1 ≤ t := by
  by_contra! h
  have h0 : t = 0 := by omega
  rw [h0,pow_zero] at ht
  omega

theorem real_loss {u : ℝ} {a x t : ℕ} (hu : 1 ≤ u*3^t)
    (ha : a*3^t ≤ 3^x) : (a:ℝ) ≤ u*3^x := by
  have hh : (a:ℝ)*3^t ≤ 3^x := by exact_mod_cast ha
  have hp : 0 ≤ u := nonneg_of_mul_nonneg_left (le_trans (by norm_num) hu) (by positivity)
  calc
    (a:ℝ) ≤ (a:ℝ)*(u*3^t) := le_mul_of_one_le_right (by positivity) hu
    _ = u*((a:ℝ)*3^t) := by rw [mul_left_comm]
    _ ≤ u*3^x := mul_le_mul_of_nonneg_left hh hp

theorem transfer_bounds {t x n B : ℕ} {u : ℝ}
    (ht : 1020 ≤ 3^t) (hu : 1 ≤ u*3^t)
    (hx : 3^(2*t) ≤ x) (hn : 3^(130*t) ≤ n) (hb : B ≤ 3^(5*t)) :
    (((B^4 + 6 : ℕ):ℝ) ≤ u*3^x) ∧ B^8 ≤ 3^x ∧ B^24 ≤ n := by
  have hl := (small ht).trans hx
  have ht' := positive ht
  refine ⟨real_loss hu ?_,power hb (by omega),le_trans (power hb ?_) hn⟩
  · have ha : B^4 ≤ 3^(20*t) := power hb (by omega)
    have hc : 6 ≤ 3^(20*t) :=
      le_trans (show 6 ≤ 3^t by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    have hj : B^4+6 ≤ 3^(20*t+1) := by
      rw [pow_succ (3:ℕ) (20*t)]
      omega
    exact prod hj le_rfl (by omega)
  · omega

theorem combine {u v c m w : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m)
    (ha : 2*u*v ≤ m) (hb : 2*u*w ≤ c) : u*(v*c+m*w) ≤ c*m := by
  linarith only [mul_le_mul_of_nonneg_right ha hc, mul_le_mul_of_nonneg_right hb hm]

-- In each gcd class the degree m satisfies n ≤ m ≤ 3^(261*t).
-- The two summands in the character estimate can each spend half the budget.
theorem ranges {n k l t : ℕ} (ht : 1020 ≤ 3^t) (hn : 3^(130*t) ≤ n)
    (hn' : n ≤ 3^(260*t)) (hk : 3^(2*t) ≤ k) (hk' : k ≤ 3^(3*t))
    (hl : 3^(4*t) ≤ l) (hl' : l ≤ 3^(5*t)) :
    RangeOK (n+k+l) l (20*t) (1000*t) := by
  have hx := small ht
  have hy : 3^(2*t) ≤ 3^(4*t) := Nat.pow_le_pow_right (by decide) (by omega)
  have hkl := hx.trans hk
  have hll := hx.trans (hy.trans hl)
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  refine ⟨by omega,by omega,by omega,?_⟩
  intro m hmi hma
  have hm : 3^(130*t) ≤ m := hn.trans (by omega)
  have hm' : m ≤ 3^(261*t) := by
    have ht1 := positive ht
    refine hma.trans (triple hn' ?_ ?_ (by omega))
    · exact hk'.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact hl'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hp : 2*3^(4*(20*t)) ≤ 3^(81*t) := prod (show 2 ≤ 3^t by omega) le_rfl (by omega)
  have ha : 2*3^(4*(20*t))*(1000*t) ≤ m :=
    (prod hp (le_trans (by omega) hx) (by omega)).trans hm
  have hq : 3*m ≤ 3^(262*t) := prod (show 3 ≤ 3^t by omega) hm' (by omega)
  have hs : (3*m)^2 + 3 ≤ 3^(525*t) := by
    have hs' : (3*m)^2 ≤ 3^(524*t) := power hq (by omega)
    have hr : 3 ≤ 3^(524*t) :=
      le_trans (show 3 ≤ 3^t by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    have hstep : 3^(524*t)*3 ≤ 3^(525*t) := prod le_rfl (show 3 ≤ 3^t by omega) (by omega)
    omega
  have hb : 2*3^(4*(20*t))*((3*m)^2+3) ≤ 3^(1000*t) := prod hp hs (by omega)
  apply combine (by positivity) (by positivity)
  · exact_mod_cast ha
  · exact_mod_cast hb


theorem absorb {u e h v : ℝ} (hu : 0 ≤ u) (he : 1 ≤ e*h) (hb : u*h^2 ≤ v) :
    u ≤ e^2 * v := by
  calc
    u ≤ u*(e*h)^2 := le_mul_of_one_le_right hu (one_le_pow₀ he)
    _ = e^2*(u*h^2) := by rw [mul_pow,mul_left_comm]
    _ ≤ e^2*v := mul_le_mul_of_nonneg_left hb (sq_nonneg e)

theorem final_bound {k l t : ℕ} {e : ℝ} (ht : 1020 ≤ 3^t) (he : 1 ≤ e*3^t)
    (hk : 0 < k) (hk' : k ≤ 3^(3*t)) (hl : 0 < l) (hl' : l ≤ 3^(5*t)) :
    2 * ((3:ℝ)^(20*t))⁻¹ ≤ (e*(1/(2*(k:ℝ)))*(1/(2*(l:ℝ))))^2 := by
  have hu : k*l ≤ 3^(8*t) := prod hk' hl' (by omega)
  have hv : 32*(k*l)^2 ≤ 3^(17*t) :=
    prod (show 32 ≤ 3^t by omega) (power hu (z:=16*t) (by omega)) (by omega)
  have hi : 32*(k*l)^2*(3^t)^2 ≤ 3^(20*t) :=
    prod hv (power le_rfl (z:=2*t) (by omega)) (by omega)
  have heq : e*(1/(2*(k:ℝ)))*(1/(2*(l:ℝ))) = e/(4*(k*l:ℝ)) := by
    field_simp
    ring
  rw [heq,div_pow,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have hu' : 2*(4*(k*l:ℝ))^2 = 32*(k*l:ℝ)^2 := by ring
  rw [hu']
  apply absorb (by positivity) he
  exact_mod_cast hi


theorem build {e : ℝ} (z : Plan e) {n t : ℕ}
    (ht : 1020 ≤ 3^t) (hs : z.size ≤ 3^t)
    (hu : 1 ≤ z.u*3^t) (he : 1 ≤ e*3^t)
    (hn : 3^(130*t) ≤ n) (hn' : n ≤ 3^(260*t)) :
    z.Scope n (3^(2*t)) (3^(4*t)) (20*t) (1000*t) := by
  have hx : 6 ≤ 3^(2*t) :=
    le_trans (show 6 ≤ 3^t by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : 3^(2*t) ≤ 3^(4*t) := Nat.pow_le_pow_right (by decide) (by omega)
  have hy := hx.trans hb
  have hk : z.size*3^(2*t) ≤ 3^(3*t) := prod hs le_rfl (by omega)
  have hl : z.size*3^(4*t) ≤ 3^(5*t) := prod hs le_rfl (by omega)
  have hb' := Nat.mul_le_mul_left z.size hb
  have hsep := hk.trans (Nat.pow_le_pow_right (by decide) (show 3*t ≤ 4*t by omega))
  obtain ⟨hjx,hsx,hnx⟩ := transfer_bounds ht hu le_rfl hn (hb'.trans hl)
  obtain ⟨hjy,hsy,hny⟩ := transfer_bounds ht hu hb hn hl
  refine ⟨hx,hy,hsep,hjx,hsx,hnx,hjy,hsy,hny,le_trans (by omega) (small ht),?_,?_⟩
  · intro k l h1 h2 h3 h4
    exact ranges ht hn hn' h1 (h2.le.trans hk) h3 (h4.le.trans hl)
  intro k l h1 h2 h3 h4
  exact final_bound ht he (by omega) (h2.le.trans hk) (by omega) (h4.le.trans hl)


end Scale

-- The prime degrees start at 3^(2*t) and 3^(4*t). Their product is
-- at most 3^(8*t), leaving slack after a square root of the reciprocal of 3^(20*t).
theorem scales {e : ℝ} (z : Plan e) (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x y r L : ℕ, z.Scope n x y r L := by
  obtain ⟨i,hi⟩ := exists_nat_gt (1 / z.u)
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / e)
  let d := 1020 + z.size + i + j
  refine ⟨3^(130*d),?_⟩
  intro n hn
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  let t := Nat.log 3 n / 130
  have hd : 130*d ≤ Nat.log 3 n := Nat.le_log_of_pow_le (by decide) hn
  have hd' : d ≤ t := by unfold t; omega
  have ht : 1 ≤ t := by unfold d at hd'; omega
  have hn1 : 3^(130*t) ≤ n := by
    refine le_trans (Nat.pow_le_pow_right (by decide) ?_) (Nat.pow_log_le_self _ hn0.ne')
    unfold t
    omega
  have hn2 : n ≤ 3^(260*t) := by
    refine le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < 3) n).le ?_
    apply Nat.pow_le_pow_right (by decide)
    unfold t at *
    omega
  have hb : d ≤ 3^t := hd'.trans (Nat.lt_pow_self (by decide : 1 < 3) (n:=t)).le
  unfold d at hb
  refine ⟨_,_,_,_,Scale.build z (by omega) (by omega) ?_ ?_ hn1 hn2⟩
  · have h : (i:ℝ) ≤ 3^t := by exact_mod_cast (show i ≤ 3^t by omega)
    rw [mul_comm]
    exact ((div_lt_iff₀ z.u_pos).mp (hi.trans_le h)).le
  · have h : (j:ℝ) ≤ 3^t := by exact_mod_cast (show j ≤ 3^t by omega)
    rw [mul_comm]
    exact ((div_lt_iff₀ he).mp (hj.trans_le h)).le

end

end F3Chowla.Plan

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

theorem rack_lower {k : ℕ} (hk : 6 ≤ k) :
    1 / (2 * (k:ℝ)) ≤ mass (rack k) := by
  have hp : 0 < k := by omega
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [(rack_bounds hk).1]

theorem scope_bound {e : ℝ} {z : Plan e} {n x y r L : ℕ}
    (he : 0 < e) (hn : 1 ≤ n) (h : z.Scope n x y r L) : |pairAvg n 1| ≤ 7 * e := by
  apply z.grouping h.hx h.hy h.hxy h.hjx h.hsx h.hnx h.hjy h.hsy h.hny
  intro k l hk hku hl hlu
  have hk' := rack_lower (h.hx.trans hk)
  have hl' := rack_lower (h.hy.trans hl)
  have he' := two_racks (h.ranges k l hk hku hl hlu) (h.small.trans hk) (by omega)
  have hb := he'.trans (h.final k l hk hku hl hlu)
  apply le_trans _ (mul_le_mul
    (mul_le_mul_of_nonneg_left hk' he.le) hl' (by positivity)
    (mul_nonneg he.le (mass_pos _)))
  apply le_of_sq_le_sq _ (by positivity)
  rwa [sq_abs]

theorem chowla (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |(corr n 1 : ℝ)| ≤ ε * 3^n := by
  have ht : 0 < ε / 7 := by positivity
  obtain ⟨z⟩ := Plan.exists_plan ht
  obtain ⟨N,hN⟩ := z.scales ht
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨x,y,r,L,h⟩ := hN n (le_of_max_le_left hn)
  have hb := scope_bound ht (le_of_max_le_right hn) h
  have heq : pairAvg n 1 = ((3:ℝ)^n)⁻¹ * (corr n 1 : ℝ) := by
    simp only [pairAvg,avg,corr,lam,Int.cast_sum,Int.cast_mul]
  rw [heq,abs_mul,abs_of_pos (by positivity : 0 < ((3:ℝ)^n)⁻¹),
    inv_mul_le_iff₀ (by positivity)] at hb
  exact hb.trans_eq (by ring)

end

end F3Chowla

end
