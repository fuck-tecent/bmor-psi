import Mathlib

namespace FI227
open Finset
private lemma hypEq (m : ℕ) (h : 1 ≤ m) :
    (m.divisors.filter (fun d => d*d ≤ m)).card +
    (m.divisors.filter (fun d => d*d < m)).card = m.divisors.card := by
  have hm : m ≠ 0 := Nat.ne_of_gt h
  have pair (d : ℕ) (hd : d ∈ m.divisors) :
      m/d ∈ m.divisors ∧ m/(m/d) = d ∧ (d*d < m ↔ ¬m/d*(m/d) ≤ m) := by
    have hv := Nat.dvd_of_mem_divisors hd
    have hq := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hv, hm⟩
    refine ⟨hq, Nat.div_div_self hv hm, ?_⟩
    rw [not_le]
    calc
      d*d < m ↔ d < m/d := by
        conv_rhs => rw [← Nat.mul_lt_mul_left (Nat.pos_of_mem_divisors hd), Nat.mul_div_cancel' hv]
      _ ↔ m < m/d*(m/d) := by
        conv_lhs => rw [← Nat.mul_lt_mul_right (Nat.pos_of_mem_divisors hq), Nat.mul_div_cancel' hv]
  refine Eq.trans (congrArg (fun k => (m.divisors.filter (fun d => d*d ≤ m)).card + k) ?_)
    (card_filter_add_card_filter_not (s := m.divisors) (fun d => d*d ≤ m))
  refine card_bij' (fun d _ => m/d) (fun d _ => m/d) ?_ ?_ ?_ ?_
  · intro d hd; obtain ⟨hd,lt⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨(pair d hd).1,(pair d hd).2.2.mp lt⟩
  · intro d hd; obtain ⟨hd,lt⟩ := mem_filter.mp hd
    obtain ⟨hq,he,_⟩ := pair d hd
    exact mem_filter.mpr ⟨hq,(pair _ hq).2.2.mpr (by rw [he]; exact lt)⟩
  · exact fun d hd => (pair d (mem_filter.mp hd).1).2.1
  · exact fun d hd => (pair d (mem_filter.mp hd).1).2.1
private lemma hypMono (m : ℕ) :
    (m.divisors.filter (fun d => d*d < m)).card ≤
      (m.divisors.filter (fun d => d*d ≤ m)).card :=
  card_le_card fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1,(mem_filter.mp hd).2.le⟩
theorem tau_le (m : ℕ) (h : 1 ≤ m) :
    m.divisors.card ≤ 2 * (m.divisors.filter (fun d => d*d ≤ m)).card := by
  have h1 := hypEq m h; have h2 := hypMono m; omega
theorem tau_ge (m : ℕ) (h : 1 ≤ m) :
    2 * (m.divisors.filter (fun d => d*d < m)).card ≤ m.divisors.card := by
  have h1 := hypEq m h; have h2 := hypMono m; omega
private theorem hypExact (m : ℕ) (h : 1 ≤ m) [Decidable (IsSquare m)] :
    m.divisors.card = 2*(m.divisors.filter (fun d => d*d ≤ m)).card -
      (if IsSquare m then 1 else 0) := by
  have hs := hypEq m h
  let B := m.divisors.filter (fun d => d*d ≤ m)
  have hpart := card_filter_add_card_filter_not (s := B) (fun d => d*d < m)
  have hsmall : B.filter (fun d => d*d < m) = m.divisors.filter (fun d => d*d < m) := by
    ext d
    simp only [B, mem_filter]
    exact ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1,le_of_lt e.2⟩, e.2⟩⟩
  rw [hsmall] at hpart
  change B.card + _ = _ at hs
  change _ = 2*B.card - _
  split
  · rename_i he
    obtain ⟨r,hr⟩ := he
    have heq : B.filter (fun d => ¬d*d < m) = {r} := by
      ext d
      simp only [B, mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨_,h1⟩,h2⟩
        exact Nat.mul_self_inj.mp (by omega)
      · intro heq; subst d
        exact ⟨⟨Nat.mem_divisors.mpr ⟨⟨r,hr⟩, by omega⟩,by omega⟩,by omega⟩
    rw [heq, card_singleton] at hpart
    omega
  · rename_i he
    have heq : B.filter (fun d => ¬d*d < m) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun d hd => ?_
      obtain ⟨hb,h2⟩ := mem_filter.mp hd
      have h1 : d*d ≤ m := (mem_filter.mp hb).2
      exact he ⟨d,le_antisymm (le_of_not_gt h2) h1⟩
    rw [heq, card_empty] at hpart
    omega
theorem arith : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
(∀ m : ℕ, 1 ≤ m →
  m.divisors.card = 2*(m.divisors.filter (fun d => d*d ≤ m)).card -
    (if IsSquare m then 1 else 0) ∧
  ArithmeticFunction.cardFactors m - ArithmeticFunction.cardDistinctFactors m =
    ∑ p ∈ m.primeFactors, (padicValNat p m - 1))) := by
  exact fun m hm => by
    classical
    refine ⟨?_,?_⟩
    · convert! hypExact m hm
    · rw [ArithmeticFunction.cardFactors_eq_sum_factorization,
        ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, Finsupp.sum,
        Nat.support_factorization, card_eq_sum_ones, ← sum_tsub_distrib]
      · refine sum_congr rfl fun p hp => ?_
        rw [Nat.padicValNat_def, Nat.factorization_def m (Nat.prime_of_mem_primeFactors hp)]
      · exact fun p hp => (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
          (by omega) (Nat.dvd_of_mem_primeFactors hp)
theorem consts : (
let ρ := ((3:ℝ)/23-1/8)*(1-2/19*(1+Real.log (7/5)))
let H := 2*(1/8+Real.log 24+1)
H < 860611/100000 ∧ 25934/100000 < 1/4+2*ρ ∧ H-2*(5/3)*ρ < 8591/1000) := by
  dsimp only
  have ht : Real.log 24 = Real.log 3 + 3*Real.log 2 := by
    rw [show (24:ℝ) = 3*2^3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hr : Real.log (7/5) < 3365/10000 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3365/10000) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  constructor
  · linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  constructor <;> linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
end FI227

namespace FI227
open Finset Filter Real
noncomputable section
private def mass (g : ℕ → ℝ) (n : ℕ) := ∑ d ∈ Icc 1 n, g d
private lemma addLog {n : ℕ} (hn : 1 ≤ n) : log (↑(n+1 : ℕ) : ℝ) ≤ log n + 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have he := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  calc
    log (↑(n+1 : ℕ) : ℝ) ≤ log (2 * n) := by
      apply log_le_log (by positivity)
      push_cast
      linarith
    _ ≤ _ := by rw [log_mul (by norm_num) hpos.ne']; linarith
private lemma sumStep {u v w t L : ℝ} (hv : 0 < v) (hw : 0 ≤ w)
    (hu : u = v + w) (ht : u ≤ L/2 - t) (hL : 0 < L) :
    1/(1/2-t/L)*w ≤ L * (log u - log v) := by
  have up : 0 < u := by linarith
  have tp : 0 < L/2-t := lt_of_lt_of_le up ht
  have eq : 1/(1/2-t/L) = L / (L/2 - t) := by
    rw [show 1/2-t/L = (L/2-t)/L by field_simp]
    rw [div_div_eq_mul_div, one_mul]
  rw [eq, div_mul_eq_mul_div]
  have hh := log_le_sub_one_of_pos (div_pos hv up)
  rw [log_div hv.ne' up.ne'] at hh
  calc
    L * w / (L/2-t) ≤ L * w / u := div_le_div_of_nonneg_left (by positivity) up ht
    _ = L * (w/u) := mul_div_assoc _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hL.le
      rw [show w / u = 1 - v/u by field_simp; linarith]
      linarith
private lemma medium (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) {C δ a b L : ℝ}
    (hM : ∀ n : ℕ, 2 ≤ n → |mass g n - log n| ≤ C)
    (hl : 0 < L) (hd : 0 < δ) (hC : C + 1 ≤ δ*L)
    (hb : 0 < 1/2-b-2*δ)
    {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m)
    (ha : (a-δ)*L ≤ mass g n) (hm : log m ≤ b*L) :
    (∑ r ∈ Ioc n m, (1/(1/2-log r/L)+δ)*g r) ≤
      (log ((1/2-a+δ)/(1/2-b-2*δ))+δ)*L := by
  let A := (1/2-δ)*L
  have hmd (k : ℕ) (hk : n ≤ k) (hk' : k ≤ m) : mass g k ≤ (b+δ)*L := by
    have hlog := log_le_log (show 0 < (k:ℝ) by exact_mod_cast (by omega : 0 < k))
      (show (k:ℝ) ≤ m by exact_mod_cast hk')
    linarith [(abs_le.mp (hM k (by omega))).2]
  have hpos (k : ℕ) (hk : n ≤ k) (hk' : k ≤ m) : 0 < A - mass g k := by
    dsimp [A]
    linarith [hmd k hk hk',mul_pos hb hl]
  let f := fun r : ℕ => (1/(1/2-log r/L)+δ)*g r
  have main (k : ℕ) (hk : n ≤ k) (hk' : k ≤ m) :
      (∑ r ∈ Ioc n k, f r) ≤ L*(log (A-mass g n)-log (A-mass g k)) +
        δ*(mass g k - mass g n) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have ih' := ih (by omega)
      rw [Finset.sum_Ioc_succ_top hk]
      have hstep : f (k+1) ≤ L*(log (A-mass g k)-log (A-mass g (k+1))) +
          δ*(mass g (k+1)-mass g k) := by
        have hinc : mass g (k+1) = mass g k + g (k+1) := sum_Icc_succ_top (by omega) _
        have hlt : A - mass g k ≤ L/2-log (↑(k+1:ℕ) : ℝ) := by
          dsimp [A]
          linarith [addLog (n := k) (by omega), (abs_le.mp (hM k (by omega))).1]
        have step := sumStep (hpos _ (by omega : n ≤ k+1) hk') (hg (k+1)) (by linarith) hlt hl
        dsimp only [f]
        rw [show mass g (k+1)-mass g k = g (k+1) by linarith,add_mul]
        exact add_le_add_left step _
      linarith only [hstep, ih']
  have hp := hpos m hnm le_rfl
  have hp' := hpos n le_rfl hnm
  have hcmp : log (A-mass g n) - log (A-mass g m) ≤
      log ((1/2-a+δ)/(1/2-b-2*δ)) := by
    rw [← log_div hp'.ne' hp.ne']
    apply log_le_log (div_pos hp' hp)
    have hlower : (1/2-b-2*δ)*L ≤ A - mass g m := by
      dsimp [A]; linarith [hmd m hnm le_rfl]
    have hupper : A - mass g n ≤ (1/2-a+δ)*L := by
      dsimp [A]; linarith [mul_pos hd hl]
    calc
      _ ≤ ((1/2-a+δ)*L)/((1/2-b-2*δ)*L) :=
        div_le_div₀ (hp'.le.trans hupper) hupper (mul_pos hb hl) hlower
      _ = _ := mul_div_mul_right _ _ hl.ne'
  have hnon : 0 ≤ mass g n := Finset.sum_nonneg fun i _ =>
    hg i
  have hle : mass g m - mass g n ≤ L := by
    linarith [hmd m hnm le_rfl,mul_pos hb hl,mul_pos hd hl]
  exact (main m hnm le_rfl).trans (by
    rw [add_mul, mul_comm _ L]
    exact add_le_add (mul_le_mul_of_nonneg_left hcmp hl.le)
      (mul_le_mul_of_nonneg_left hle hd.le))
private lemma floorMass (g : ℕ → ℝ) {C : ℝ}
    (hm : ∀ n : ℕ, 2 ≤ n → |mass g n - log n| ≤ C)
    {X a : ℝ} (hX : 1 < X) (_ha : 0 < a) (hsize : log 2 ≤ a * log X) :
    2 ≤ ⌊X^a⌋₊ ∧ log (⌊X^a⌋₊ : ℝ) ≤ a*log X ∧
    a*log X - (C+1) ≤ mass g ⌊X^a⌋₊ ∧ mass g ⌊X^a⌋₊ ≤ a*log X+C := by
  have hx := zero_lt_one.trans hX
  have hy := Real.rpow_pos_of_pos hx a
  have he : log (X^a) = a*log X := log_rpow hx _
  have hn : 2 ≤ ⌊X^a⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, ← log_le_log_iff (by norm_num) hy, he]
    exact hsize
  have hlog := log_le_log (show (0:ℝ) < ⌊X^a⌋₊ by exact_mod_cast (by omega : 0 < ⌊X^a⌋₊))
    (Nat.floor_le hy.le)
  have hu := Nat.lt_floor_add_one (X^a)
  have hl := log_le_log hy hu.le
  have hplus := addLog (show 1 ≤ ⌊X^a⌋₊ by omega)
  push_cast at hplus
  obtain ⟨h1,h2⟩ := abs_le.mp (hm _ hn)
  exact ⟨hn,by linarith,by linarith,by linarith⟩
private def hits (S : Finset ℕ) (v : ℕ → ℕ) (d : ℕ) : ℝ :=
  ((S.filter fun p => d ∣ v p).card : ℝ)
private lemma join {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 m, f d) + (∑ d ∈ Ioc m n, f d) = ∑ d ∈ Icc 1 n, f d := by
  rw [← sum_union]
  · congr 1
    ext
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  · exact disjoint_left.mpr fun d hd hd' => (mem_Ioc.mp hd').1.not_ge (mem_Icc.mp hd).2
private lemma rearrange (S T : Finset ℕ) (v : ℕ → ℕ) :
    (∑ d ∈ T, hits S v d) = ∑ p ∈ S, ((T.filter fun d => d ∣ v p).card:ℝ) := by
  unfold hits
  simp_rw [← Finset.sum_boole]
  exact sum_comm
private lemma hyp (S P : Finset ℕ) (v : ℕ → ℕ) {X A k : ℕ}
    (hv : ∀ p ∈ S, 1 ≤ v p ∧ p ≤ v p + A ∧ v p ≤ X+A)
    (hk : k = Nat.sqrt (X+A)) (hp : ∀ d ∈ P, 1 ≤ d ∧ d*d ≤ k) :
    let T := ∑ p ∈ S, ((v p).divisors.card:ℝ)
    2 * (∑ d ∈ P, hits S v d) - 2 * ((k:ℝ)+A+1)*P.card ≤ T ∧
    T ≤ 2 * (∑ d ∈ Icc 1 k, hits S v d) := by
  intro T
  rw [rearrange,rearrange]
  constructor
  · let B := S.filter fun p => p ≤ k+A
    have hB : (B.card:ℝ) ≤ (k:ℝ)+A+1 := by
      have h : B ⊆ range (k+A+1) :=
        fun p h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
      simpa using (show (B.card:ℝ) ≤ (range (k+A+1)).card by exact_mod_cast card_le_card h)
    have hs (p : ℕ) (h : p ∈ S) :
        2 * ((P.filter fun d => d ∣ v p).card:ℝ) ≤
        ((v p).divisors.card:ℝ) + if p ∈ B then 2*(P.card:ℝ) else 0 := by
      obtain ⟨h1,h2,_⟩ := hv p h
      split
      · exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast card_filter_le _ _) (by norm_num))
      · rename_i hb
        have hp' : k+A < p := lt_of_not_ge (fun hl => hb (mem_filter.mpr ⟨h,hl⟩))
        have hsub : (P.filter fun d => d ∣ v p) ⊆
            (v p).divisors.filter fun d => d*d < v p := by
          intro d hd
          obtain ⟨hd1,hd2⟩ := mem_filter.mp hd
          exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd2,by omega⟩,
            lt_of_le_of_lt (hp d hd1).2 (by omega)⟩
        rw [add_zero]
        exact_mod_cast (Nat.mul_le_mul_left 2 (card_le_card hsub)).trans (tau_ge (v p) h1)
    have t := sum_le_sum hs
    rw [← mul_sum, sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (show B ⊆ S from filter_subset _ _), sum_const, nsmul_eq_mul] at t
    dsimp [T]
    linarith only [t, mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card)]
  · rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    obtain ⟨h1,_,h2⟩ := hv p h
    have hsub : ((v p).divisors.filter fun d => d*d ≤ v p) ⊆
        (Icc 1 k).filter fun d => d ∣ v p := by
      intro d hd
      obtain ⟨hd1,hd2⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd1,
        hk.symm ▸ Nat.le_sqrt.mpr (hd2.trans h2)⟩, Nat.dvd_of_mem_divisors hd1⟩
    exact_mod_cast (tau_le (v p) h1).trans (Nat.mul_le_mul_left 2 (card_le_card hsub))
private def cap (t : ℝ) := if t ≤ 31/64 then 1/(1/2-t) else 64
private def tail (δ : ℝ) := log ((1/2-(1/8-δ)+δ)/(1/2-31/64-2*δ))
private def low (δ r : ℝ) := 1/8 + r - 6*δ
private def high (δ r : ℝ) := 1/8 + tail δ + 1 - 5/3*r + 210*δ
set_option maxHeartbeats 650000 in
private lemma counts (g h : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d)
    (R : Finset ℕ) {n m k : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hmk : m ≤ k)
    {L V δ r : ℝ} (hL : 0 < L) (hV : 0 < V) (hd : 0 < δ) (hd1 : δ < 1/100)
    (hR : R ⊆ Ioc n m) (hR1 : ∀ d ∈ R, 1/8 ≤ log d / L)
    (hR2 : (r-δ)*L ≤ ∑ d ∈ R, g d)
    (hR3 : (∑ d ∈ R, |h d-g d*V|) ≤ δ*V*L)
    (he : (∑ d ∈ Icc 1 n, |h d-g d*V|) ≤ δ*V*L)
    (hu : ∀ d ∈ Ioc n k, h d ≤ 1+(cap (log d/L)+δ)*g d*V)
    (hlo : (1/8-2*δ)*L ≤ mass g n) (hhi : mass g n ≤ 1/8*L)
    (hml : (31/64-δ)*L ≤ mass g m) (hku : mass g k ≤ (1/2+2*δ)*L)
    (hm : log m ≤ 31/64*L)
    (hmt : (∑ d ∈ Ioc n m, (1/(1/2-log d/L)+δ)*g d) ≤ (tail δ+δ)*L) :
    low δ r * V * L ≤ (∑ d ∈ Icc 1 n ∪ R, h d) ∧
    (∑ d ∈ Icc 1 k, h d) ≤ high δ r * V * L + k := by
  have hh (P : Finset ℕ) :
      |(∑ d ∈ P, h d) - (∑ d ∈ P, g d)*V| ≤ ∑ d ∈ P, |h d-g d*V| := by
    rw [sum_mul, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hn' := abs_le.mp ((hh _).trans he)
  have hR' := abs_le.mp ((hh _).trans hR3)
  unfold mass at *
  constructor
  · rw [sum_union (show Disjoint (Icc 1 n) R from disjoint_left.mpr fun d hd hr =>
      (mem_Ioc.mp (hR hr)).1.not_ge (mem_Icc.mp hd).2)]
    unfold low
    linarith only [hn'.1,hR'.1,mul_le_mul_of_nonneg_right hlo hV.le,
      mul_le_mul_of_nonneg_right hR2 hV.le,mul_pos (mul_pos hd hV) hL]
  let f := fun d : ℕ => (1/(1/2-log d/L)+δ)*g d
  have hmed (d : ℕ) (hdm : d ∈ Ioc n m) :
      h d ≤ 1 + f d * V +
      (if d ∈ R then |h d-g d*V| - 5/3*g d*V else 0) := by
    obtain ⟨hdn,hdm'⟩ := mem_Ioc.mp hdm
    have ht : log d/L ≤ 31/64 := (div_le_iff₀ hL).mpr
      ((log_le_log (by exact_mod_cast (show 0 < d by omega))
        (show (d:ℝ) ≤ m by exact_mod_cast hdm')).trans hm)
    unfold f
    split
    · rename_i hr
      have h1 : (8:ℝ)/3 ≤ 1/(1/2-log d/L) := by
        rw [le_div_iff₀ (by linarith : 0 < 1/2-log d/L)]
        linarith [hR1 d hr]
      have h2 := mul_le_mul_of_nonneg_right (h1.trans (le_add_of_nonneg_right hd.le))
        (mul_nonneg (hg d) hV.le)
      linarith only [h2, le_abs_self (h d-g d*V)]
    · have u := hu d (mem_Ioc.mpr ⟨hdn,hdm'.trans hmk⟩)
      simpa only [cap,ite_eq_left ht,add_zero] using u
  have ht (d : ℕ) (hdm : d ∈ Ioc m k) :
      h d ≤ 1 + (64+δ)*g d*V := by
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hdm
    have hcap : cap (log d/L) ≤ 64 := by
      unfold cap
      split
      · rename_i hab
        rw [div_le_iff₀ (by linarith : 0 < 1/2-log d/L)]
        linarith
      · exact le_rfl
    exact (hu d (mem_Ioc.mpr ⟨hnm.trans_lt hl,hr⟩)).trans (by have := hg d; gcongr)
  have t := sum_le_sum ht
  have u := sum_le_sum hmed
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_mul,← mul_sum] at t
  rw [sum_add_distrib,← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hR,
      sum_sub_distrib,← sum_mul,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
      mul_one,← sum_mul] at u
  change (∑ d ∈ Ioc n m, f d) ≤ _ at hmt
  have htail : (∑ d ∈ Ioc m k,g d) ≤ (1/64+3*δ)*L := by
    linarith only [join (hn.trans hnm) hmk g,hml,hku]
  have hrest : (64+δ)*(∑ d ∈ Ioc m k,g d)*V ≤ (1+196*δ)*L*V := by
    have hh : (64+δ)*(1/64+3*δ) ≤ 1+196*δ := by nlinarith
    apply mul_le_mul_of_nonneg_right _ hV.le
    exact (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 64+δ)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hh hL.le)
  have hcards : ((Ioc n m).card:ℝ) + (Ioc m k).card ≤ k := by
    exact_mod_cast (show (Ioc n m).card + (Ioc m k).card ≤ k by
      rw [Nat.card_Ioc,Nat.card_Ioc]; omega)
  unfold high
  linarith only [join hn hnm h,join (hn.trans hnm) hmk h,hn'.2,u,t,hcards,
    hR3, hrest,mul_le_mul_of_nonneg_right hR2 hV.le,
    mul_le_mul_of_nonneg_right hhi hV.le, mul_le_mul_of_nonneg_right hmt hV.le,
    mul_pos (mul_pos hd hV) hL]
private lemma leSq {X A d : ℕ} (hx : 1 < (X:ℝ)) {a : ℝ} (ha : a ≤ 1/2)
    (hd : (d:ℝ) ≤ (X:ℝ)^a) : d ≤ Nat.sqrt (X+A) := by
  apply Nat.le_sqrt.mpr
  have hw := rpow_le_rpow_of_exponent_le hx.le ha
  rw [← Real.sqrt_eq_rpow] at hw
  have h : (d:ℝ)^2 ≤ X := (Real.le_sqrt (by positivity) (by positivity)).mp (hd.trans hw)
  rw [← pow_two]
  exact (show d^2 ≤ X by exact_mod_cast h).trans (Nat.le_add_right X A)
private lemma sqQu {X A d : ℕ} (hx : 1 < (X:ℝ))
    (hd : (d:ℝ) ≤ (X:ℝ)^((1:ℝ)/4)) : d*d ≤ Nat.sqrt (X+A) := by
  apply leSq hx (a := 1/2) le_rfl
  rw [Nat.cast_mul,show (1:ℝ)/2=1/4+1/4 by norm_num,rpow_add (by positivity : 0 < (X:ℝ))]
  exact mul_self_le_mul_self (by positivity) hd
set_option maxHeartbeats 750000 in
private lemma step (S : Finset ℕ) (v : ℕ → ℕ) (g : ℕ → ℝ) (R : Finset ℕ)
    {X A : ℕ} (hx : 1 < (X:ℝ)) (hA : A ≤ X)
    (hv : ∀ p ∈ S, 1 ≤ v p ∧ p ≤ v p + A ∧ v p ≤ X+A)
    (hg : ∀ i, 0 ≤ g i) {C δ r V : ℝ} (hd : 0 < δ) (hd' : δ < 1/200)
    (hV : 0 < V) (hM : ∀ n : ℕ, 2 ≤ n → |mass g n - log n| ≤ C)
    (hC : C+1 ≤ δ*log X) (hsize : log 2 ≤ (1/8-δ)*log X)
    (hR : ∀ d ∈ R, (X:ℝ)^((1:ℝ)/8) < (d:ℝ) ∧ (d:ℝ) ≤ (X:ℝ)^((3:ℝ)/23))
    (hR2 : (r-δ)*log X ≤ ∑ d ∈ R, g d)
    (hR3 : (∑ d ∈ R, |hits S v d-g d*V|) ≤ δ*V*log X)
    (he : (∑ d ∈ Icc 1 X, if (d:ℝ) ≤ (X:ℝ)^(1/8-δ) then
      |hits S v d-g d*V| else 0) ≤ δ*V*log X)
    (hu : ∀ d : ℕ, (X:ℝ)^(1/8-δ) < (d:ℝ) → d*d ≤ X+A →
      hits S v d ≤ 1+(cap (log d/log X)+δ)*g d*V) :
    let T := ∑ p ∈ S, ((v p).divisors.card:ℝ)
    let err := 2*((A:ℝ)+4)*(X:ℝ)^((3:ℝ)/4)
    2*low δ r*V*log X - err ≤ T ∧ T ≤ 2*high δ r*V*log X + err := by
  intro T err
  let n := ⌊(X:ℝ)^(1/8-δ)⌋₊
  let m := ⌊(X:ℝ)^((31:ℝ)/64)⌋₊
  let k := Nat.sqrt (X+A)
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have hpow {s t : ℝ} (h : s ≤ t) := rpow_le_rpow_of_exponent_le hx.le h
  have hn' : (n:ℝ) ≤ (X:ℝ)^(1/8-δ) := Nat.floor_le (by positivity)
  have hnX : n ≤ X := by
    have h := hn'.trans (hpow (show 1/8-δ ≤ 1 by linarith))
    rw [rpow_one] at h; exact_mod_cast h
  have hnm : n ≤ m := Nat.floor_mono (hpow (by linarith))
  have hmk : m ≤ k := leSq hx (a := 31/64) (by norm_num) (Nat.floor_le (by positivity))
  obtain ⟨hn,_,hnl,hnu⟩ := floorMass g hM hx (show 0 < 1/8-δ by linarith) hsize
  obtain ⟨hm,hmlog,hml,_⟩ := floorMass g hM hx (show (0:ℝ) < 31/64 by norm_num)
    (by nlinarith)
  change 2 ≤ n at hn
  change 2 ≤ m at hm
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk : (k:ℝ) ≤ 2*Real.sqrt X := by
    have hkk : (k:ℝ)^2 ≤ X+(A:ℝ) := by exact_mod_cast Nat.sqrt_le' (X+A)
    have ha : (A:ℝ) ≤ X := by exact_mod_cast hA
    nlinarith [Real.sq_sqrt hx0.le,Real.sqrt_nonneg (X:ℝ)]
  have hku : mass g k ≤ (1/2+2*δ)*log X := by
    have t := log_le_log hk0 hk
    rw [log_mul (by norm_num) (by positivity),Real.log_sqrt hx0.le] at t
    linarith [(abs_le.mp (hM k (by omega))).2,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      mul_pos hd hl]
  have hR' : R ⊆ Ioc n m := by
    intro d h
    obtain ⟨h1,h2⟩ := hR d h
    exact mem_Ioc.mpr ⟨by exact_mod_cast ((hn'.trans (hpow (by linarith))).trans_lt h1),
      Nat.le_floor (h2.trans (hpow (by norm_num)))⟩
  have hR1 : ∀ d ∈ R, 1/8 ≤ log d/log X := by
    intro d h
    rw [le_div_iff₀ hl, ← Real.log_rpow hx0]
    exact log_le_log (by positivity) (hR d h).1.le
  have he' : (∑ d ∈ Icc 1 n, |hits S v d-g d*V|) ≤ δ*V*log X := by
    rw [← sum_filter] at he
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => abs_nonneg _)).trans he
    intro d h
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans hnX⟩,
      (show (d:ℝ) ≤ n by exact_mod_cast h2).trans hn'⟩
  have hmed := medium g hg hM hl hd hC (b := 31/64) (a := 1/8-δ)
    (by linarith) hn hnm (by linarith) hmlog
  have hboth := counts g (hits S v) hg R (by omega : 1 ≤ n) hnm hmk hl hV hd
    (by linarith) hR' hR1 hR2 hR3 he' (fun d hd => hu d
      (lt_of_not_ge fun h => (mem_Ioc.mp hd).1.not_ge (Nat.le_floor h))
      (Nat.le_sqrt.mp (mem_Ioc.mp hd).2))
    (by linarith) (by linarith) (by linarith) hku hmlog hmed
  let P := Icc 1 n ∪ R
  have hp : ∀ d ∈ P, 1 ≤ d ∧ (d:ℝ) ≤ (X:ℝ)^((1:ℝ)/4) := by
    intro d hd
    rcases mem_union.mp hd with h|h
    · obtain ⟨h1,h2⟩ := mem_Icc.mp h
      exact ⟨h1,((show (d:ℝ) ≤ n by exact_mod_cast h2).trans hn').trans (hpow (by linarith))⟩
    · have := (mem_Ioc.mp (hR' h)).1
      exact ⟨by omega,(hR d h).2.trans (hpow (by norm_num))⟩
  have hcard : (P.card:ℝ) ≤ (X:ℝ)^((1:ℝ)/4) := by
    have hsub : P ⊆ Icc 1 ⌊(X:ℝ)^((1:ℝ)/4)⌋₊ := fun i hi =>
      mem_Icc.mpr ⟨(hp i hi).1,Nat.le_floor (hp i hi).2⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  obtain ⟨hlo,hhi⟩ := hyp S P v hv (show k = _ from rfl)
    (fun i hi => ⟨(hp i hi).1,sqQu hx (hp i hi).2⟩)
  have hh : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hx.le
  have h1 : (k:ℝ)+A+1 ≤ ((A:ℝ)+4)*Real.sqrt X := by nlinarith [Nat.cast_nonneg (α:=ℝ) A]
  have h2 : err = 2*((A:ℝ)+4)*Real.sqrt X*(X:ℝ)^((1:ℝ)/4) := by
    unfold err
    rw [Real.sqrt_eq_rpow, mul_assoc _ ((X:ℝ)^((1:ℝ)/2)),
      ← rpow_add hx0]
    norm_num
  have hb : 2*((k:ℝ)+A+1)*P.card ≤ err := by
    rw [h2, mul_assoc 2 _ (Real.sqrt _)]
    gcongr
  have hb' : 2*(k:ℝ) ≤ err := by
    have h3 : (1:ℝ) ≤ (X:ℝ)^((1:ℝ)/4) := Real.one_le_rpow hx.le (by norm_num)
    rw [h2,mul_assoc 2 _ (Real.sqrt _),mul_assoc]
    have h4 : (k:ℝ) ≤ (A+4:ℝ)*Real.sqrt X := by linarith [Nat.cast_nonneg (α:=ℝ) A]
    exact mul_le_mul_of_nonneg_left (h4.trans (le_mul_of_one_le_right (by positivity) h3)) (by norm_num)
  change low δ r * V * log X ≤ (∑ d ∈ P, hits S v d) ∧ _ at hboth
  exact ⟨by linarith only [hlo,hboth.1,hb],by linarith only [hhi,hboth.2,hb']⟩
private lemma chooseParam (r ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/200 ∧ 1/4+2*r-ε < 2*low δ r ∧
    2*high δ r < 2*(1/8+log 24+1)-2*(5/3)*r+ε := by
  have hc : ContinuousAt (fun d => 2*high d r) 0 := by
    unfold high tail
    fun_prop (disch := norm_num)
  have he : 2*high 0 r < 2*(1/8+log 24+1)-2*(5/3)*r+ε := by
    have ht : tail 0 = log 24 := by unfold tail; congr 1; norm_num
    unfold high
    rw [ht]
    linarith
  have hl : ContinuousAt (fun d => 2*low d r) 0 := by unfold low; fun_prop
  have h : ∀ᶠ d in nhds (0:ℝ), d < 1/200 ∧ 1/4+2*r-ε < 2*low d r ∧
      2*high d r < 2*(1/8+log 24+1)-2*(5/3)*r+ε :=
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/200)).and
      ((hl.eventually (lt_mem_nhds (by unfold low; linarith : 1/4+2*r-ε < 2*low 0 r))).and
        (hc.eventually (gt_mem_nhds he)))
  exact ((show ∀ᶠ d in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < d from self_mem_nhdsWithin).and (h.filter_mono
    (nhdsWithin_le_nhds : nhdsWithin (0:ℝ) (Set.Ioi 0) ≤ nhds 0))).exists
private lemma compareMain (A : ℕ) (U : ℕ → ℝ) {D κ p q u v : ℝ}
    (hD : 0 < D) (hk : 0 < κ) (hp : p < 2*u) (hq : 2*v < q)
    (hU : Tendsto (fun X : ℕ => U X*(log X)^2/X) atTop (nhds κ)) :
    ∀ᶠ X : ℕ in atTop, 0 < U X ∧
      p*(κ*D*X/log X) ≤ 2*u*(D*U X)*log X-2*(A+4:ℝ)*(X:ℝ)^((3:ℝ)/4) ∧
      2*v*(D*U X)*log X+2*(A+4:ℝ)*(X:ℝ)^((3:ℝ)/4) ≤ q*(κ*D*X/log X) := by
  have hlim : Tendsto (fun X : ℕ => log X / (X:ℝ)^((1:ℝ)/4)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have he := hlim.const_mul (2*(A+4:ℝ))
  have h1 := (hU.const_mul (2*u*D)).sub he
  have h2 := (hU.const_mul (2*v*D)).add he
  filter_upwards [eventually_ge_atTop 2, hU.eventually (lt_mem_nhds hk),
    h1.eventually (lt_mem_nhds (show p*(κ*D) < _ by linarith [mul_lt_mul_of_pos_right hp (mul_pos hk hD)])),
    h2.eventually (gt_mem_nhds (show _ < q*(κ*D) by linarith [mul_lt_mul_of_pos_right hq (mul_pos hk hD)]))]
    with X hX hu h1' h2'
  have hx : 1 < (X:ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have heq : (X:ℝ)^((3:ℝ)/4) = X / (X:ℝ)^((1:ℝ)/4) := by
    rw [show (3:ℝ)/4=1-1/4 by norm_num,rpow_sub hx0,rpow_one]
  rw [lt_div_iff₀ hx0, zero_mul] at hu
  refine ⟨pos_of_mul_pos_left hu (sq_nonneg _), ?_, ?_⟩
  · rw [heq]
    field_simp at h1' ⊢
    linarith only [h1']
  · rw [heq]
    field_simp at h2' ⊢
    linarith only [h2']
set_option maxHeartbeats 750000 in
private lemma transfer (S : ℕ → Finset ℕ) (v : ℕ → ℕ) (A : ℕ)
    (hv : ∀ X, ∀ p ∈ S X, 1 ≤ v p ∧ p ≤ v p + A ∧ v p ≤ X+A)
    (g : ℕ → ℝ) (D κ : ℝ) (U : ℕ → ℝ) (hD : 0 < D) (hk : 0 < κ) (hg : ∀ d, 0 ≤ g d)
    (hM : ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |(∑ d ∈ Icc 1 N, g d)-D*log N| ≤ C)
    (hU : Tendsto (fun X : ℕ => U X*(log X)^2/X) atTop (nhds κ))
    (hest : ∀ η ε : ℝ, 0 < η → η < 1/8 → 0 < ε → ∀ᶠ X : ℕ in atTop,
      (∑ d ∈ Icc 1 X, if (d:ℝ) ≤ (X:ℝ)^η then |hits (S X) v d-g d*U X| else 0)
        ≤ ε*U X*log X ∧
      ∀ d : ℕ, (X:ℝ)^η < (d:ℝ) → d*d ≤ X+A →
        hits (S X) v d ≤ 1+(cap (log d/log X)+ε)*g d*U X)
    (R : ℕ → Finset ℕ) (r : ℝ) (_hr : 0 ≤ r)
    (hR : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      (∀ d ∈ R X, (X:ℝ)^((1:ℝ)/8) < (d:ℝ) ∧ (d:ℝ) ≤ (X:ℝ)^((3:ℝ)/23)) ∧
      (r-ε)*D*log X ≤ (∑ d ∈ R X, g d) ∧
      (∑ d ∈ R X, |hits (S X) v d-g d*U X|) ≤ ε*U X*log X)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (1/4+2*r-ε)*(κ*D*X/log X) ≤ (∑ p ∈ S X, ((v p).divisors.card:ℝ)) ∧
      (∑ p ∈ S X, ((v p).divisors.card:ℝ)) ≤
        (2*(1/8+log 24+1)-2*(5/3)*r+ε)*(κ*D*X/log X) := by
  obtain ⟨C,hC⟩ := hM
  let f := fun d => g d / D
  have hf : ∀ d, 0 ≤ f d := fun d => div_nonneg (hg _) hD.le
  have hF : ∀ N : ℕ, 2 ≤ N → |mass f N - log N| ≤ C/D := by
    intro N hn
    unfold mass f
    rw [← sum_div, show (∑ d ∈ Icc 1 N, g d)/D-log N =
      ((∑ d ∈ Icc 1 N, g d)-D*log N)/D by field_simp, abs_div,abs_of_pos hD]
    exact div_le_div_of_nonneg_right (hC _ (by omega)) hD.le
  obtain ⟨δ,hd,hd',h1,h2⟩ := chooseParam r ε hε
  let e := min δ (δ*D)
  have he : 0 < e := lt_min hd (mul_pos hd hD)
  have heta : (0:ℝ) < 1/8-δ := by linarith
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop A,
    lim.eventually (eventually_ge_atTop ((C/D+1)/δ)),
    lim.eventually (eventually_ge_atTop (log 2/(1/8-δ))),
    compareMain A U hD hk h1 h2 hU,hest _ e heta (by linarith) he,hR e he] with
      X hX hA hc hs hmain hestX hRX
  obtain ⟨hu,hlo,hhi⟩ := hmain
  obtain ⟨hrange,hloR,herr⟩ := hRX
  obtain ⟨herr',hupp⟩ := hestX
  have hx : (1:ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hl := log_pos hx
  have he1 : e ≤ δ := min_le_left _ _
  have he2 : e*U X*log X ≤ δ*(D*U X)*log X := by
    rw [← mul_assoc δ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hu.le) hl.le
  have hr : (r-δ)*log X ≤ ∑ d ∈ R X, f d := by
    unfold f
    rw [← sum_div, le_div_iff₀ hD]
    linarith only [hloR,mul_le_mul_of_nonneg_right he1 (mul_pos hD hl).le]
  have eq (d : ℕ) : f d*(D*U X) = g d*U X := by unfold f; field_simp
  have ht := step (S X) v f (R X) hx hA (hv X) hf hd hd' (mul_pos hD hu) hF
    ((div_le_iff₀' hd).mp hc) ((div_le_iff₀' heta).mp hs) hrange hr
    (by simp_rw [eq]; exact herr.trans he2) (by simp_rw [eq]; exact herr'.trans he2)
    (fun d h hd2 => by
      rw [mul_assoc _ (f d),eq,← mul_assoc]
      exact (hupp d h hd2).trans (by have := hg d; gcongr))
  exact ⟨hlo.trans ht.1,ht.2.trans hhi⟩
set_option maxHeartbeats 750000 in
theorem titch : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let FI := fun X : ℕ => (Finset.range (X+1)).filter (fun p : ℕ =>
  p.Prime ∧ ∃ (l : ℕ) (m : ℤ), l.Prime ∧ (p : ℤ) = (l : ℤ)^2 + m^2)
let S := fun (a : ℤ) (X : ℕ) => (FI X).filter (fun p : ℕ => 0 < (p : ℤ)+a)
let n := fun (a : ℤ) (p : ℕ) => ((p : ℤ)+a).toNat
let hits := fun a X (d : ℕ) => (((S a X).filter (fun p => d ∣ n a p)).card : ℝ)
let L := fun X : ℕ => Real.log X
let H := 2*(1/8+Real.log 24+1)
(∀ (a : ℤ) (g : ℕ → ℝ) (D κ : ℝ) (U : ℕ → ℝ), a ≠ 0 → 0 < D → 0 < κ →
  (∀ d, 0 ≤ g d) →
  (∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |(∑ d ∈ Finset.Icc 1 N, g d)-D*L N| ≤ C) →
  Filter.Tendsto (fun X : ℕ => U X*(L X)^2/X) Filter.atTop (nhds κ) →
  (∀ η ε : ℝ, 0 < η → η < 1/8 → 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
    (∑ d ∈ Finset.Icc 1 X, if (d : ℝ) ≤ (X : ℝ)^η then |hits a X d-g d*U X| else 0)
       ≤ ε*U X*L X ∧
    ∀ d : ℕ, (X : ℝ)^η < (d : ℝ) → d*d ≤ X+a.natAbs →
      hits a X d ≤ 1+((if L d/L X ≤ 31/64 then 1/(1/2-L d/L X) else 64)+ε)*g d*U X) →
  ∀ (R : ℕ → Finset ℕ) (r : ℝ), 0 ≤ r →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
      (∀ d ∈ R X, (X : ℝ)^((1:ℝ)/8) < (d : ℝ) ∧ (d : ℝ) ≤ (X : ℝ)^((3:ℝ)/23)) ∧
      (r-ε)*D*L X ≤ (∑ d ∈ R X, g d) ∧
      (∑ d ∈ R X, |hits a X d-g d*U X|) ≤ ε*U X*L X) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
      let T := ∑ p ∈ S a X, ((n a p).divisors.card : ℝ)
      let main := κ*D*X/L X
      (1/4+2*r-ε)*main ≤ T ∧ T ≤ (H-2*(5/3)*r+ε)*main)
) := by
  intro FI S n cnt L H a g D κ U _ hD hk hg
  have hv : ∀ X, ∀ p ∈ S a X, 1 ≤ n a p ∧ p ≤ n a p + a.natAbs ∧ n a p ≤ X+a.natAbs := by
    intro X p hp
    have hz : p < X+1 ∧ 0 < (p:ℤ)+a := by
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      obtain ⟨h,hz⟩ := mem_filter.mp hp
      exact ⟨mem_range.mp (mem_filter.mp h).1,hz⟩
    dsimp only [n]
    omega
  have h := transfer (S a) (n a) a.natAbs hv g D κ U hD hk hg
  dsimp only [H,L,cnt]
  unfold hits cap at h
  convert! h

end
end FI227

namespace FI227
open Finset Real Filter Chebyshev
noncomputable section
private def meanW (n : ℕ) := ∑ p ∈ n.primesLE, log p / p
private lemma thetaDiff {n : ℕ} (hn : 1 ≤ n) (hd : 1/2 ≤ theta n / n) :
    meanW n + (log (↑(n+1 : ℕ) : ℝ) - log n)/4 + theta (n+1 : ℕ)/(↑(n+1 : ℕ) : ℝ)
      ≤ meanW (n+1) + theta n / n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have he : meanW (n+1) - meanW n =
      (theta (n+1 : ℕ) - theta n) / (↑(n+1 : ℕ) : ℝ) := by
    simp only [meanW, theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, sum_filter,
      sum_range_succ, add_sub_cancel_left]
    split <;> simp
  have hs := log_le_sub_one_of_pos (show 0 < (↑(n+1 : ℕ) : ℝ)/n by positivity)
  rw [log_div (by positivity) hp.ne'] at hs
  have hh : (↑(n+1 : ℕ) : ℝ)/n - 1 = 1/(n:ℝ) := by push_cast; field_simp; ring
  rw [hh] at hs
  have hh' : 1/(n:ℝ)/4 + theta n/(↑(n+1 : ℕ) : ℝ) ≤ theta n/n := by
    have ht := (le_div_iff₀ hp).mp hd
    push_cast
    field_simp
    linarith
  rw [sub_div] at he
  linarith
private lemma thetaBand : ∀ᶠ y : ℝ in atTop,
    log y / 8 ≤ ∑ p ∈ ⌊y^2⌋₊.primesLE \ ⌊y⌋₊.primesLE, log p / p := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)))
  filter_upwards [eventually_ge_atTop (↑N : ℝ), eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 40)] with y hN' hy hly
  let n := ⌊y⌋₊
  let m := ⌊y^2⌋₊
  have hnn : 1 ≤ n := Nat.le_floor (by push_cast; linarith)
  have hnm : n ≤ m := Nat.floor_mono (by nlinarith : y ≤ y^2)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm : (1:ℝ) ≤ m := by exact_mod_cast hnn.trans hnm
  have hm' : (0:ℝ) < m := by linarith
  have hb (k : ℕ) (hk : n ≤ k) :
      meanW n + (log k - log n)/4 + theta k/k ≤ meanW k + theta n/n := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have h := thetaDiff (hnn.trans hk) (hN k ((Nat.le_floor hN').trans hk))
      linarith
  have hlog := log_le_log hn (show (n:ℝ) ≤ y from Nat.floor_le (by linarith))
  have hmp : y^2 ≤ 2*m := (Nat.lt_floor_add_one (y^2)).le.trans (by change (m:ℝ)+1 ≤ 2*m; linarith)
  have hlog' := log_le_log (show 0 < y^2 by positivity) hmp
  rw [log_pow,log_mul (by norm_num) hm'.ne'] at hlog'
  push_cast at hlog'
  have htn := (div_le_iff₀ hn).2 (theta_le_log4_mul_x hn.le)
  have htm := div_nonneg (theta_nonneg (m:ℝ)) hm'.le
  rw [sum_sdiff_eq_sub (Nat.primesLE_mono hnm)]
  change log y / 8 ≤ meanW m - meanW n
  linarith [hb m hnm, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
private def probW (S : Finset ℕ) (u : ℕ → ℝ) (T : Finset ℕ) :=
  (∏ p ∈ T, u p) * (∏ p ∈ S \ T, (1-u p))
private lemma pgf (S : Finset ℕ) (u : ℕ → ℝ) (z : ℝ) :
    (∑ T ∈ S.powerset, z^T.card * probW S u T) = ∏ p ∈ S, (1+(z-1)*u p) := by
  have h : (fun p => 1+(z-1)*u p) = fun p => z*u p + (1-u p) := by ext;ring
  rw [h,Finset.prod_add]
  simp only [probW, prod_mul_distrib, prod_const, mul_assoc]
private lemma tailParam (k : ℕ) :
    ∃ t : ℝ, 1 ≤ t ∧ (1+64*t)^k + 2 ≤ exp t := by
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_exp_div_pow_atTop k).eventually (eventually_ge_atTop (65^k+2)))).exists
  have ht0 : 0 < t := by linarith
  have hh : (65^k+2)*t^k ≤ exp t := (le_div_iff₀ (by positivity)).mp ht'
  have hg := pow_le_pow_left₀ (by positivity) (show 1+64*t ≤ 65*t by linarith) k
  rw [mul_pow] at hg
  exact ⟨t,ht,by linarith [one_le_pow₀ ht (n:=k)]⟩
private lemma probBound (S : Finset ℕ) (u : ℕ → ℝ) (k : ℕ) (t : ℝ) (ht : 1 ≤ t)
    (he : (1+64*t)^k + 2 ≤ exp t)
    (hu : ∀ p ∈ S, 0 ≤ u p ∧ u p ≤ 1 ∧ 64*t*u p ≤ 1)
    (hm : 1/32 ≤ ∑ p ∈ S, u p) :
    1 / exp ((2+64*t)*(2*t)) ≤
      ∑ T ∈ S.powerset, if k < T.card then probW S u T else 0 := by
  let M := ∑ p ∈ S, u p
  let b := 2*t / M
  let z := 1+b
  let Q := exp ((2+64*t)*(2*t))
  change 1/32 ≤ M at hm
  have hm0 : 0 < M := by linarith
  have ht0 : 0 < t := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hz : 1 ≤ z := by dsimp [z]; linarith
  have hQ : 0 < Q := exp_pos _
  have hbe : b*M = 2*t := div_mul_cancel₀ _ hm0.ne'
  have hbu : b ≤ 64*t := by
    unfold b
    rw [div_le_iff₀ hm0]
    nlinarith
  have hw (T : Finset ℕ) (hT : T ∈ S.powerset) : 0 ≤ probW S u T :=
    mul_nonneg (prod_nonneg fun p hp => (hu _ (mem_powerset.mp hT hp)).1)
      (prod_nonneg fun p hp => sub_nonneg.mpr (hu p (mem_sdiff.mp hp).1).2.1)
  have ht1 : (∑ T ∈ S.powerset, probW S u T) = 1 := by simpa using pgf S u 1
  have hlow : exp t ≤ ∑ T ∈ S.powerset, z^T.card * probW S u T := by
    rw [pgf]
    have hsum : (∑ p ∈ S, b * u p / 2) = t := by
      rw [← sum_div, ← mul_sum, show (∑ p ∈ S,u p) = M from rfl, hbe]
      ring
    calc
      _ = ∏ p ∈ S, exp (b * u p / 2) := by rw [← exp_sum, hsum]
      _ ≤ _ := by
        refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun p hp => ?_
        obtain ⟨hu0,_,hu2⟩ := hu p hp
        have hx : b*u p ≤ 1 := (mul_le_mul_of_nonneg_right hbu hu0).trans hu2
        have hx0 := mul_nonneg hb.le hu0
        refine (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
        rw [div_le_iff₀ (by linarith : 0 < 1 - b*u p/2)]
        dsimp [z]
        nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
  have hhigh : (∑ T ∈ S.powerset, (z^2)^T.card * probW S u T) ≤ Q := by
    rw [pgf]
    calc
      _ ≤ ∏ p ∈ S, exp ((z^2-1)*u p) := by
        apply prod_le_prod₀
        · intro p hp
          have := (hu p hp).1
          have := sub_nonneg.mpr (one_le_pow₀ hz (n:=2))
          positivity
        · intro p _
          rw [add_comm]
          exact add_one_le_exp _
      _ ≤ Q := by
        rw [← exp_sum, ← mul_sum]
        apply exp_le_exp.mpr
        change (z^2-1)*M ≤ _
        calc
          _ = (2+b)*(2*t) := by rw [← hbe];dsimp [z];ring
          _ ≤ _ := by gcongr
  let tail := fun T : Finset ℕ => if k < T.card then probW S u T else 0
  have hs (T : Finset ℕ) (hT : T ∈ S.powerset) :
      z^T.card * probW S u T ≤ (1+64*t)^k * probW S u T +
      (z^2)^T.card * probW S u T / Q + Q*tail T := by
    have hw0 := hw T hT
    by_cases h : k < T.card
    · have hy : z^T.card ≤ (z^2)^T.card / Q + Q := by
        rw [← pow_mul, mul_comm 2, pow_mul, ← sub_le_iff_le_add, le_div_iff₀ hQ]
        nlinarith [sq_nonneg (z^T.card-Q),sq_nonneg (z^T.card),sq_nonneg Q]
      have hmul := mul_le_mul_of_nonneg_right hy hw0
      rw [show tail T = probW S u T by simp [tail, h]]
      rw [add_mul, div_mul_eq_mul_div₀] at hmul
      exact hmul.trans (add_le_add_left (le_add_of_nonneg_left
        (mul_nonneg (show 0 ≤ (1+64*t)^k by positivity) hw0)) _)
    · have hzk := (pow_le_pow_right₀ hz (not_lt.mp h)).trans
        (pow_le_pow_left₀ (by linarith) (show z ≤ 1+64*t by unfold z; linarith) k)
      rw [show tail T = 0 by simp [tail, h], mul_zero, add_zero]
      exact (mul_le_mul_of_nonneg_right hzk hw0).trans (le_add_of_nonneg_right (by positivity))
  have hupp := hlow.trans (sum_le_sum hs)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_div, ← mul_sum, ht1] at hupp
  change 1/Q ≤ ∑ T ∈ S.powerset, tail T
  exact (div_le_iff₀' hQ).mpr (by linarith [div_le_one_of_le₀ hhigh hQ.le])
private def band (X : ℕ) (e : ℝ) : Finset ℕ := (range (X+1)).filter fun p : ℕ =>
  p.Prime ∧ (X:ℝ)^(e/2) < (p:ℝ) ∧ (p:ℝ) ≤ (X:ℝ)^e
private lemma bandMass (X : ℕ) (e : ℝ) (he : e ≤ 1/2) (hx : 1 < (X:ℝ))
    (u : ℕ → ℝ) (hu : ∀ p ∈ band X e, 1/(2*(p:ℝ)) ≤ u p ∧ u p ≤ 2/(p:ℝ))
    (t : ℝ) (ht : 1 ≤ t) (hY : 128*t ≤ (X:ℝ)^(e/2))
    (hlog : log ((X:ℝ)^(e/2)) / 8 ≤
      ∑ p ∈ ⌊((X:ℝ)^(e/2))^2⌋₊.primesLE \ ⌊(X:ℝ)^(e/2)⌋₊.primesLE, log p / p) :
    (∀ p ∈ band X e, 0 ≤ u p ∧ u p ≤ 1 ∧ 64*t*u p ≤ 1) ∧ 1/32 ≤ ∑ p ∈ band X e, u p := by
  let y := (X:ℝ)^(e/2)
  have hy : 1 < y := by unfold y; linarith
  have hl := log_pos hy
  have hy2 : y^2 = (X:ℝ)^e := by
    unfold y
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (X:ℝ)) (e/2) 2]
    congr 1
    push_cast
    ring
  have hp (p : ℕ) (h : p ∈ band X e) : 0 ≤ u p ∧ u p ≤ 1 ∧ 64*t*u p ≤ 1 := by
    have hp0 : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp h).2.1.pos
    have hp1 : 128*t ≤ p := hY.trans (mem_filter.mp h).2.2.1.le
    obtain ⟨h1,h2⟩ := hu p h
    refine ⟨le_trans (by positivity) h1,h2.trans ((div_le_iff₀ hp0).mpr (by linarith)),?_⟩
    have ht0 : 0 < t := by linarith
    refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 64*t)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hp0]
    linarith
  refine ⟨hp,?_⟩
  have eq : ⌊y^2⌋₊.primesLE \ ⌊y⌋₊.primesLE = band X e := by
    ext p
    simp only [band, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hp',hpp⟩,hn⟩
      have hx' : (p:ℝ) ≤ (X:ℝ)^e := hy2 ▸
        (show (p:ℝ) ≤ y^2 from (Nat.le_floor_iff (by positivity)).mp hp')
      have hx'' : (X:ℝ)^e ≤ X := by
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx.le (show e ≤ 1 by linarith)
      exact ⟨by exact_mod_cast hx'.trans hx'',hpp,
        lt_of_not_ge (fun h => hn ⟨Nat.le_floor h,hpp⟩),hx'⟩
    · rintro ⟨_,hpp,hlow,hhi⟩
      exact ⟨⟨Nat.le_floor (hy2.symm ▸ hhi),hpp⟩,
        fun hh => (Nat.floor_lt (by positivity : 0 ≤ y)).mpr hlow |>.not_ge hh.1⟩
  change log y/8 ≤ ∑ p ∈ ⌊y^2⌋₊.primesLE \ ⌊y⌋₊.primesLE, log p / p at hlog
  rw [eq] at hlog
  have hh : log y/8 ≤ 4 * log y * ∑ p ∈ band X e, u p := by
    rw [mul_sum]
    refine hlog.trans (sum_le_sum fun p h => ?_)
    have hpos : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp h).2.1.pos
    have hle := log_le_log hpos (show (p:ℝ) ≤ y^2 by rw [hy2];exact (mem_filter.mp h).2.2.2)
    rw [log_pow] at hle
    push_cast at hle
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu p h).1 (by positivity : 0 ≤ 4*log y))
    field_simp
    linarith
  exact le_of_mul_le_mul_left (by linarith) hl
private lemma fails (X m k : ℕ) (e : ℝ) (hx : 1 < X) (hm : 1 ≤ m)
    (h : (m:ℝ) ≤ (X:ℝ)^(e/2*((k:ℝ)+1))) (he : 0 < e) :
    ¬ k < ((band X e).filter fun p => p ∣ m).card := by
  intro hk
  let S := (band X e).filter fun p => p ∣ m
  have hs : S.Nonempty := card_pos.mp ((Nat.zero_le k).trans_lt hk)
  have hxs : (1:ℝ) ≤ X := by exact_mod_cast hx.le
  have hprod : ∏ p ∈ S, p ∣ m := Finset.prod_primes_dvd m
    (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2.1.prime)
    (fun p hp => (mem_filter.mp hp).2)
  have hlt : (∏ _p ∈ S, (X:ℝ)^(e/2)) < ∏ p ∈ S, (p:ℝ) :=
    prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity)
      (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2.2.1) hs
  rw [prod_const, ← Nat.cast_prod] at hlt
  have hpow : ((X:ℝ)^(e/2))^(k+1) ≤ ((X:ℝ)^(e/2))^S.card :=
    pow_le_pow_right₀ (one_le_rpow hxs (by positivity)) hk
  rw [← Real.rpow_mul_natCast (by positivity)] at hpow
  push_cast at hpow
  exact (h.trans_lt (hpow.trans_lt hlt)).not_ge (by exact_mod_cast Nat.le_of_dvd hm hprod)
set_option maxHeartbeats 700000 in
private theorem events0 :
(∀ (a : ℤ) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
  let k := ⌊2/ε⌋₊
  let B := fun X : ℕ => ((Finset.range (X+1)).filter (fun p : ℕ =>
    p.Prime ∧ (X : ℝ)^(ε/2) < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ)^ε))
  let event := fun (X m : ℕ) => k < ((B X).filter (fun p => p ∣ m)).card
  (∀ X m : ℕ, 1 < X → 1 ≤ m → m ≤ X+a.natAbs →
    ((X+a.natAbs : ℕ) : ℝ) ≤ (X : ℝ)^(ε/2*((k : ℝ)+1)) → ¬ event X m) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ (A : Finset ℕ) (wt : ℕ → ℝ), A.Nonempty →
      (∀ m ∈ A, 1 ≤ m ∧ m ≤ X+a.natAbs) →
      (∀ p ∈ B X, 1/(2*(p : ℝ)) ≤ wt p ∧ wt p ≤ 2/(p : ℝ)) →
      (A.filter (event X)).card = 0 ∧
      c ≤ (∑ T ∈ (B X).powerset, if k < T.card then
        (∏ p ∈ T, wt p) * (∏ p ∈ B X \ T, (1-wt p)) else 0) -
        ((A.filter (event X)).card : ℝ)/A.card) := by
  intro a ε hε he k B event
  have never (X m : ℕ) (hx : 1 < X) (hm : 1 ≤ m) (hma : m ≤ X+a.natAbs)
      (heq : ((X+a.natAbs:ℕ):ℝ) ≤ (X:ℝ)^(ε/2*((k:ℝ)+1))) : ¬ event X m :=
    fails X m k ε hx hm ((show (m:ℝ) ≤ ((X+a.natAbs:ℕ):ℝ) by exact_mod_cast hma).trans heq) hε
  refine ⟨never,?_⟩
  obtain ⟨t,ht,he'⟩ := tailParam k
  refine ⟨1 / exp ((2+64*t)*(2*t)),by positivity,?_⟩
  have hp : 0 < ε/2*((k:ℝ)+1)-1 := by
    have hh : 2/ε < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ hε).mp hh]
  have hy : Tendsto (fun X : ℕ => (X:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun X : ℕ => (X:ℝ)^(ε/2*((k:ℝ)+1)-1)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  filter_upwards [hy.eventually thetaBand, hy.eventually (eventually_ge_atTop (128*t)),
      hh.eventually (eventually_ge_atTop 2), eventually_ge_atTop 2,
      eventually_ge_atTop a.natAbs] with X hlog hy' hh' hx ha
  have hx' : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hbound : ((X+a.natAbs:ℕ):ℝ) ≤ (X:ℝ)^(ε/2*((k:ℝ)+1)) := by
    apply le_trans (b := 2*(X:ℝ))
    · push_cast
      linarith [show (a.natAbs:ℝ) ≤ X by exact_mod_cast ha]
    · change 2 ≤ (X:ℝ)^(ε/2*((k:ℝ)+1)-1) at hh'
      have hm := mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg X)
      rwa [← rpow_add_one (by linarith : (X:ℝ) ≠ 0), sub_add_cancel] at hm
  intro A u _ hA hu
  have hem : (A.filter (event X)).card = 0 := by
    rw [card_eq_zero,filter_eq_empty_iff]
    exact fun ⦃m⦄ hm => never X m (by omega) (hA m hm).1 (hA m hm).2 hbound
  obtain ⟨hu',hm⟩ := bandMass X ε he hx' u hu t ht hy' hlog
  refine ⟨hem,?_⟩
  rw [hem,Nat.cast_zero,zero_div,sub_zero]
  exact probBound (B X) u k t ht he' hu' hm
set_option maxHeartbeats 700000 in
theorem events : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
(∀ (a : ℤ) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
  let k := ⌊2/ε⌋₊
  let B := fun X : ℕ => ((Finset.range (X+1)).filter (fun p : ℕ =>
    p.Prime ∧ (X : ℝ)^(ε/2) < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ)^ε))
  let event := fun (X m : ℕ) => k < ((B X).filter (fun p => p ∣ m)).card
  (∀ X m : ℕ, 1 < X → 1 ≤ m → m ≤ X+a.natAbs →
    ((X+a.natAbs : ℕ) : ℝ) ≤ (X : ℝ)^(ε/2*((k : ℝ)+1)) → ¬ event X m) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ (A : Finset ℕ) (wt : ℕ → ℝ), A.Nonempty →
      (∀ m ∈ A, 1 ≤ m ∧ m ≤ X+a.natAbs) →
      (∀ p ∈ B X, 1/(2*(p : ℝ)) ≤ wt p ∧ wt p ≤ 2/(p : ℝ)) →
      (A.filter (event X)).card = 0 ∧
      c ≤ (∑ T ∈ (B X).powerset, if k < T.card then
        (∏ p ∈ T, wt p) * (∏ p ∈ B X \ T, (1-wt p)) else 0) -
        ((A.filter (event X)).card : ℝ)/A.card)) := by
  exact fun a ε hp he => by
    have base := events0 a ε hp he
    dsimp only at base ⊢
    convert! base
end
end FI227

namespace FI227
open Real Filter Finset
open ArithmeticFunction (cardFactors cardDistinctFactors cardFactors_mul cardFactors_apply_prime_pow cardDistinctFactors_eq_length_dedup_primeFactorsList cardFactors_apply cardDistinctFactors_eq_card_primeFactors)
noncomputable section
private lemma cutCount {x u : ℝ} (hx : 1 < x) (hu : 0 < u)
    {m : ℕ} (hm : 0 < m) (hmx : (m:ℝ) ≤ x^2)
    {f : ℕ → ℕ} (hf : f = (fun k => cardFactors k) ∨ f = (fun k => cardDistinctFactors k)) :
    let s := ∏ p ∈ m.primeFactors, if (p:ℝ) ≤ x^(1/u) then p^(padicValNat p m) else 1
    (f s:ℝ) ≤ f m ∧ (f m:ℝ) ≤ f s + 2*u := by
  intro s
  let z := x^(1/u)
  let g := fun p : ℕ => p^(padicValNat p m)
  let T := m.primeFactors.filter (fun p : ℕ => ¬(p:ℝ) ≤ z)
  let q := ∏ p ∈ T, g p
  have he : s * q = m := by
    dsimp only [s,q,T,g,z]
    rw [← prod_filter, prod_filter_mul_prod_filter_not]
    refine (prod_congr rfl fun p hp => ?_).trans (Nat.prod_primeFactors_pow_factorization hm.ne').symm
    rw [Nat.factorization_def m (Nat.prime_of_mem_primeFactors hp),Nat.padicValNat_def]
  have hs := left_ne_zero_of_mul (show s*q ≠ 0 by rw [he]; exact hm.ne')
  have hq := right_ne_zero_of_mul (show s*q ≠ 0 by rw [he]; exact hm.ne')
  have hqle : q ≤ m := Nat.le_of_dvd hm ⟨s,by rw [mul_comm, he]⟩
  have hx0 := zero_lt_one.trans hx
  have hz : 0 < z := by unfold z; positivity
  have hp : ∀ R : Finset ℕ, R ⊆ T → (∏ p ∈ R, g p) ≠ 0 ∧
      z^(cardFactors (∏ p ∈ R, g p)) ≤ ((∏ p ∈ R, g p : ℕ):ℝ) := by
    intro R hr
    induction R using Finset.induction_on with
    | empty => simp
    | @insert p R hnot ih =>
      obtain ⟨hR,ihR⟩ := ih (fun i hi => hr (mem_insert_of_mem hi))
      obtain ⟨hpm,hbig⟩ := mem_filter.mp (hr (mem_insert_self p R))
      have pp := Nat.prime_of_mem_primeFactors hpm
      have gp : g p ≠ 0 := pow_ne_zero _ pp.ne_zero
      rw [prod_insert hnot, cardFactors_mul gp hR, pow_add, Nat.cast_mul]
      refine ⟨mul_ne_zero gp hR,mul_le_mul ?_ ihR (by positivity) (by positivity)⟩
      unfold g
      rw [cardFactors_apply_prime_pow pp,Nat.cast_pow]
      exact pow_le_pow_left₀ hz.le (le_of_not_ge hbig) _
  have hΩ : (cardFactors q : ℝ) ≤ 2*u := by
    have h := (hp T Subset.rfl).2.trans ((show (q:ℝ) ≤ m by exact_mod_cast hqle).trans hmx)
    change (x^(1/u))^(cardFactors q) ≤ x^2 at h
    rw [← rpow_mul_natCast hx0.le, ← rpow_natCast x 2, rpow_le_rpow_left_iff hx] at h
    push_cast at h
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hu] at h
    exact h
  have H : f s ≤ f m ∧ f m ≤ f s + cardFactors q := by
    rw [← he]
    rcases hf with rfl|rfl
    · simp [cardFactors_mul hs hq]
    · have hld : cardDistinctFactors q ≤ cardFactors q := by
        rw [cardDistinctFactors_eq_length_dedup_primeFactorsList,cardFactors_apply]
        exact q.primeFactorsList.dedup_sublist.length_le
      simp only [cardDistinctFactors_eq_card_primeFactors, Nat.primeFactors_mul hs hq] at hld ⊢
      exact ⟨card_le_card subset_union_left, (card_union_le _ _).trans (Nat.add_le_add_left hld _)⟩
  exact ⟨by exact_mod_cast H.1,
    (show (f m:ℝ) ≤ f s + (cardFactors q:ℝ) by exact_mod_cast H.2).trans (by gcongr)⟩
private def phi (t : ℝ) := 1/2 + (∫ x in (0:ℝ)..t, exp (-x^2/2)) / √(2*π)
private lemma phiBound (t v B : ℝ) (hb : ∀ x ∈ Set.uIoc t v, exp (-x^2/2) ≤ B) :
    |phi v - phi t| ≤ B * |v-t| := by
  have hc : Continuous (fun x : ℝ => exp (-x^2/2)) := by fun_prop
  have hπ : 1 ≤ √(2*π) := le_sqrt_of_sq_le (by linarith [Real.two_le_pi])
  unfold phi
  rw [add_sub_add_left_eq_sub, ← sub_div,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    abs_div,abs_of_nonneg (sqrt_nonneg _)]
  apply le_trans (div_le_self (abs_nonneg _) hπ)
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact hb x hx
private lemma phiScale {l b u : ℝ} (hb : 1 ≤ b) (hbl : b ≤ l)
    (hlb : l ≤ 2*b) (hlu : l-b ≤ u) (t d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 2*u) :
    |phi ((l+t*√l-b-d)/√b) - phi t| ≤ 8*u/√l := by
  have hb0 : 0 < b := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hs : 1 ≤ √b := le_sqrt_of_sq_le (by simpa using hb)
  have hsq := sqrt_le_sqrt hbl
  have hdiff : √l - √b ≤ u := by
    nlinarith [sq_sqrt hb0.le, sq_sqrt (hb0.le.trans hbl),mul_nonneg
      (sub_nonneg.mpr hsq) (show 0 ≤ √l + √b - 1 by linarith)]
  let r := √l/√b
  have hr : 1 ≤ r := (one_le_div (by positivity : 0 < √b)).mpr hsq
  have h1 : |phi (r*t) - phi t| ≤ u/√b := by
    have hh : ∀ x ∈ Set.uIoc t (r*t), exp (-x^2/2) ≤ exp (-t^2/2) := by
      intro x hx
      rw [exp_le_exp]
      rcases le_total 0 t with ht|ht
      · rw [Set.uIoc_of_le (by nlinarith : t ≤ r*t)] at hx
        nlinarith [hx.1]
      · rw [Set.uIoc_of_ge (by nlinarith : r*t ≤ t)] at hx
        nlinarith [hx.2]
    have htail : exp (-t^2/2) * |t| ≤ 1 := by
      rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
      nlinarith [add_one_le_exp (t^2/2),sq_nonneg (|t|-1),sq_abs t]
    refine (phiBound _ _ _ hh).trans ?_
    rw [← sub_one_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr),
      mul_left_comm]
    refine (mul_le_mul_of_nonneg_left htail (sub_nonneg.mpr hr)).trans ?_
    rw [mul_one]
    unfold r
    rw [div_sub_one (by positivity : √b ≠ 0)]
    exact div_le_div_of_nonneg_right hdiff (by positivity)
  have h2 : |phi ((l+t*√l-b-d)/√b) - phi (r*t)| ≤ 3*u/√b := by
    refine (phiBound _ _ 1 fun x _ => exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])).trans ?_
    rw [one_mul,show (l+t*√l-b-d)/√b - r*t = (l-b-d)/√b by unfold r; ring,
      abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)
  have h3 : √l ≤ 2*√b := sqrt_le_left (by positivity) |>.mpr (by nlinarith [sq_sqrt hb0.le])
  refine (abs_sub_le _ (phi (r*t)) _).trans ((add_le_add h2 h1).trans ?_)
  rw [← add_div, div_le_div_iff₀ (by positivity : 0 < √b) (show 0 < √l by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h3 hu0]
private lemma normErr {C K A c u l L : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hck : 1 ≤ c*K) (hlL : l = log L) (hL : 0 < L)
    (hl : 2 ≤ l) (hu : u = K * log l) (ha : log l ≤ A*l) :
    C * (exp (-c*u)+L^(-A)) + C / √l + 8*u/√l ≤
      (3*C+8*K)*(1+log l)/√l := by
  have hl0 : 0 < l := by linarith
  have hll := log_nonneg (show 1 ≤ l by linarith)
  have hsq : √l ≤ l := sqrt_le_left hl0.le |>.mpr (by nlinarith)
  have hdec : exp (-log l) ≤ 1 / √l := by
    rw [exp_neg, exp_log hl0, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hsq
  have hc1 : exp (-c*u) ≤ 1 / √l := by
    refine le_trans (exp_le_exp.mpr ?_) hdec
    rw [hu]
    linarith only [mul_le_mul_of_nonneg_right hck hll]
  have hc2 : L^(-A) ≤ 1 / √l := by
    rw [rpow_def_of_pos hL]
    apply le_trans _ hdec
    rw [exp_le_exp, ← hlL]
    linarith
  have hpos := sqrt_pos_of_pos hl0
  refine le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) hC.le) le_rfl) le_rfl) ?_
  rw [hu]
  field_simp
  nlinarith [mul_nonneg hC.le hll]
private lemma gComparison {S : Finset ℕ} {n f small : ℕ → ℕ}
    (prob : (ℕ → Prop) → ℝ) (model : Set ℕ → ℝ)
    {C K c A L b u l : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hck : 1 ≤ c*K) (hlL : l = log L) (hL : 0 < L) (hl : 2 ≤ l)
    (hu : u = K * log l) (hA' : log l ≤ A*l) (hu0 : 0 < u)
    (hb1 : 1 ≤ b) (hbl : b ≤ l) (h2b : l ≤ 2*b) (hlu : l-b ≤ u)
    (hap : ∀ E : Set ℕ, |prob (fun m => small m ∈ E) - model E| ≤ C*(exp (-c*u)+L^(-A)))
    (hcdf : ∀ s : ℝ, |model {i | (i : ℝ) ≤ b+s*√b} - phi s| ≤ C/√l)
    (hgap : ∀ p ∈ S, (small (n p):ℝ) ≤ f (n p) ∧ (f (n p):ℝ) ≤ small (n p) + 2*u)
    (mono : ∀ P Q : ℕ → Prop, (∀ p ∈ S, P (n p) → Q (n p)) → prob P ≤ prob Q)
    (t : ℝ) : |prob (fun m => (f m:ℝ) ≤ l+t*√l) - phi t| ≤ (3*C+8*K)*(1+log l)/√l := by
  let T := l + t * √(l)
  let D := (3*C + 8*K)*(1+log (l))/√(l)
  have hprob : ∀ d : ℝ, 0 ≤ d → d ≤ 2*u →
      |prob (fun m => (small m : ℝ) ≤ T-d) - phi t| ≤ D := by
    intro d hd hd'
    let s := (l+t*√(l)-b-d)/√b
    let E := {i : ℕ | (i:ℝ) ≤ T-d}
    have h1 : |prob (fun m => (small m : ℝ) ≤ T-d) - model E| ≤
        C*(exp (-c*u)+L^(-A)) := hap E
    have h2 : |model E - phi s| ≤ C/√(l) := by
      have he : T-d = b+s*√b := by
        dsimp only [T,s]
        rw [div_mul_cancel₀ _ ((sqrt_pos_of_pos (show 0 < b by linarith only [hb1])).ne')]
        ring
      dsimp only [E]
      rw [he]
      exact hcdf s
    have h3 : |phi s - phi t| ≤ 8*u/√(l) :=
      phiScale hb1 hbl h2b hlu t d hd hd'
    have h4 : C*(exp (-c*u)+L^(-A))+C/√(l)+8*u/√(l) ≤ D :=
      normErr hC hK hck hlL hL hl hu hA'
    exact (abs_sub_le _ (phi s) _).trans ((add_le_add
      ((abs_sub_le _ (model E) _).trans (add_le_add h1 h2)) h3).trans h4)
  have hlow := (abs_le.mp (hprob (2*u) (by positivity) le_rfl)).1
  have hhigh := (abs_le.mp (hprob 0 le_rfl (by positivity))).2
  rw [sub_zero] at hhigh
  refine abs_le.mpr ⟨hlow.trans (sub_le_sub ?_ le_rfl),
    le_trans (sub_le_sub ?_ le_rfl) hhigh⟩
  · apply mono
    intro p hp h
    exact (hgap p hp).2.trans ((le_sub_iff_add_le).mp h)
  · apply mono
    intro p hp h
    exact (hgap p hp).1.trans h
set_option maxHeartbeats 700000 in
theorem normal : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let FI := fun X : ℕ => (Finset.range (X+1)).filter (fun p : ℕ =>
  p.Prime ∧ ∃ (l : ℕ) (m : ℤ), l.Prime ∧ (p : ℤ) = (l : ℤ)^2 + m^2)
let S := fun (a : ℤ) (X : ℕ) => (FI X).filter (fun p : ℕ => 0 < (p : ℤ)+a)
let n := fun (a : ℤ) (p : ℕ) => ((p : ℤ)+a).toNat
let L := fun X : ℕ => Real.log X
(let Φ := fun t : ℝ => 1/2 + (∫ x in (0 : ℝ)..t, Real.exp (-x^2/2))/Real.sqrt (2*Real.pi)
 let l := fun X => Real.log (L X)
 ∀ (a : ℤ) (f : ℕ → ℕ) (K c A C : ℝ) (μ : ℕ → ℕ → ℝ),
   (f = (fun m => ArithmeticFunction.cardFactors m) ∨
    f = (fun m => ArithmeticFunction.cardDistinctFactors m)) →
   0 < K → 0 < c → 1 ≤ c*K → 0 < A → 0 < C →
   let u := fun X => K*Real.log (l X)
   let y := fun X : ℕ => (X : ℝ)^((1:ℝ)/u X)
   let small := fun X (m : ℕ) =>
     f (∏ p ∈ m.primeFactors, if (p : ℝ) ≤ y X then p^(padicValNat p m) else 1)
   let prob := fun X (F : ℕ → Prop) =>
     (((S a X).filter (fun p => F (n a p))).card : ℝ)/(S a X).card
   let model := fun X (E : Set ℕ) => ∑' i : ℕ, if i ∈ E then μ X i else 0
   (∀ᶠ X : ℕ in Filter.atTop,
     (S a X).Nonempty ∧ (∀ i, 0 ≤ μ X i) ∧ HasSum (μ X) 1 ∧
     (∀ E : Set ℕ, |prob X (fun m => small X m ∈ E) - model X E| ≤
       C*(Real.exp (-c*u X)+(L X)^(-A))) ∧
     (∀ t : ℝ, let b := Real.log (Real.log (y X))
               |model X {i | (i : ℝ) ≤ b+t*Real.sqrt b} - Φ t| ≤ C/Real.sqrt (l X))) →
   ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ t : ℝ,
     |prob X (fun m => (f m : ℝ) ≤ l X+t*Real.sqrt (l X)) - Φ t| ≤
       D*(1+Real.log (l X))/Real.sqrt (l X))) := by
  intro FI S n L Φ l a f K c A C μ hf hK _ hck hA hC u y small prob model happ
  have ht : Tendsto l atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htl : Tendsto (fun X => log (l X)) atTop atTop := tendsto_log_atTop.comp ht
  refine ⟨3*C + 8*K,by positivity,?_⟩
  filter_upwards [happ,eventually_ge_atTop 2,eventually_ge_atTop a.natAbs,
    ht.eventually (eventually_ge_atTop 2),htl.eventually (eventually_ge_atTop (1/K)),
    ht.eventually (isLittleO_log_id_atTop.bound hA),
    ht.eventually (isLittleO_log_id_atTop.bound (by positivity : (0:ℝ)<1/(2*K)))]
      with X happX hX hXa hl hlog hA' hK'
  obtain ⟨_,_,_,hap,hcdf⟩ := happX
  intro t
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx0 := zero_lt_one.trans hx
  have hL : 0 < L X := Real.log_pos hx
  have hll := log_nonneg (show 1 ≤ l X by linarith)
  have hl0 : 0 < l X := by linarith
  change ‖log (l X)‖ ≤ A * ‖l X‖ at hA'
  change ‖log (l X)‖ ≤ 1/(2*K) * ‖l X‖ at hK'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hll, abs_of_pos hl0] at hA' hK'
  have hu : 1 ≤ u X := (div_le_iff₀' hK).mp hlog
  have hu0 : 0 < u X := by linarith
  have hu2 : 2*u X ≤ l X := by
    change 2 * (K * log (l X)) ≤ l X
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : (0:ℝ) < 2*K)] at hK'
    linarith
  let b := log (log (y X))
  have hb : b = l X - log (u X) := by
    change log (log ((X:ℝ)^(1/u X))) = log (Real.log (X:ℝ)) - log (u X)
    rw [log_rpow hx0,div_mul_eq_mul_div,one_mul,log_div (log_pos hx).ne' hu0.ne']
  have hlogu := log_le_sub_one_of_pos hu0
  have hb1 : 1 ≤ b := by linarith
  have hbl : b ≤ l X := by linarith [log_nonneg hu]
  have h2b : l X ≤ 2*b := by linarith
  have hgap : ∀ p ∈ S a X, (small X (n a p):ℝ) ≤ f (n a p) ∧
      (f (n a p):ℝ) ≤ small X (n a p) + 2*u X := by
    intro p hp
    have hd : p < X+1 ∧ 0 < (p:ℤ)+a := by
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      obtain ⟨hp',hp0⟩ := mem_filter.mp hp
      exact ⟨mem_range.mp (mem_filter.mp hp').1,hp0⟩
    have hn : 0 < n a p := by dsimp only [n]; omega
    have hn' : n a p ≤ X^2 := by
      have he : n a p ≤ X+X := by dsimp only [n]; omega
      exact he.trans (by nlinarith)
    have h := cutCount (f := f) hx hu0 hn (by exact_mod_cast hn') hf
    dsimp only [small,y]
    dsimp only at h
    convert! h
  have mono : ∀ P Q : ℕ → Prop, (∀ p ∈ S a X, P (n a p) → Q (n a p)) →
      prob X P ≤ prob X Q := by
    intro P Q h
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    dsimp only [prob]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hp,hp0⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,h p hp hp0⟩
  exact gComparison (n := n a) (S := S a X) (f := f) (small := small X)
    (prob X) (model X) (L := L X) (l := l X) (u := u X) (b := b)
    hC hK hck rfl hL hl rfl hA' hu0 hb1 hbl h2b (by linarith only [hb,hlogu])
    hap hcdf hgap mono t
end
end FI227

theorem Conjectures.QuadraticPrimes.FiTitchmarshAndErdosKac : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let FI := fun X : ℕ => (Finset.range (X+1)).filter (fun p : ℕ =>
  p.Prime ∧ ∃ (l : ℕ) (m : ℤ), l.Prime ∧ (p : ℤ) = (l : ℤ)^2 + m^2)
let S := fun (a : ℤ) (X : ℕ) => (FI X).filter (fun p : ℕ => 0 < (p : ℤ)+a)
let n := fun (a : ℤ) (p : ℕ) => ((p : ℤ)+a).toNat
let hits := fun a X (d : ℕ) => (((S a X).filter (fun p => d ∣ n a p)).card : ℝ)
let L := fun X : ℕ => Real.log X
let ρ := ((3:ℝ)/23-1/8)*(1-2/19*(1+Real.log (7/5)))
let H := 2*(1/8+Real.log 24+1)
(∀ m : ℕ, 1 ≤ m →
  m.divisors.card = 2*(m.divisors.filter (fun d => d*d ≤ m)).card -
    (if IsSquare m then 1 else 0) ∧
  ArithmeticFunction.cardFactors m - ArithmeticFunction.cardDistinctFactors m =
    ∑ p ∈ m.primeFactors, (padicValNat p m - 1)) ∧
H < 860611/100000 ∧ 25934/100000 < 1/4+2*ρ ∧ H-2*(5/3)*ρ < 8591/1000 ∧
(∀ (a : ℤ) (g : ℕ → ℝ) (D κ : ℝ) (U : ℕ → ℝ), a ≠ 0 → 0 < D → 0 < κ →
  (∀ d, 0 ≤ g d) →
  (∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |(∑ d ∈ Finset.Icc 1 N, g d)-D*L N| ≤ C) →
  Filter.Tendsto (fun X : ℕ => U X*(L X)^2/X) Filter.atTop (nhds κ) →
  (∀ η ε : ℝ, 0 < η → η < 1/8 → 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
    (∑ d ∈ Finset.Icc 1 X, if (d : ℝ) ≤ (X : ℝ)^η then |hits a X d-g d*U X| else 0)
       ≤ ε*U X*L X ∧
    ∀ d : ℕ, (X : ℝ)^η < (d : ℝ) → d*d ≤ X+a.natAbs →
      hits a X d ≤ 1+((if L d/L X ≤ 31/64 then 1/(1/2-L d/L X) else 64)+ε)*g d*U X) →
  ∀ (R : ℕ → Finset ℕ) (r : ℝ), 0 ≤ r →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
      (∀ d ∈ R X, (X : ℝ)^((1:ℝ)/8) < (d : ℝ) ∧ (d : ℝ) ≤ (X : ℝ)^((3:ℝ)/23)) ∧
      (r-ε)*D*L X ≤ (∑ d ∈ R X, g d) ∧
      (∑ d ∈ R X, |hits a X d-g d*U X|) ≤ ε*U X*L X) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop,
      let T := ∑ p ∈ S a X, ((n a p).divisors.card : ℝ)
      let main := κ*D*X/L X
      (1/4+2*r-ε)*main ≤ T ∧ T ≤ (H-2*(5/3)*r+ε)*main) ∧
(∀ (a : ℤ) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
  let k := ⌊2/ε⌋₊
  let B := fun X : ℕ => ((Finset.range (X+1)).filter (fun p : ℕ =>
    p.Prime ∧ (X : ℝ)^(ε/2) < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ)^ε))
  let event := fun (X m : ℕ) => k < ((B X).filter (fun p => p ∣ m)).card
  (∀ X m : ℕ, 1 < X → 1 ≤ m → m ≤ X+a.natAbs →
    ((X+a.natAbs : ℕ) : ℝ) ≤ (X : ℝ)^(ε/2*((k : ℝ)+1)) → ¬ event X m) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
    ∀ (A : Finset ℕ) (π : ℕ → ℝ), A.Nonempty →
      (∀ m ∈ A, 1 ≤ m ∧ m ≤ X+a.natAbs) →
      (∀ p ∈ B X, 1/(2*(p : ℝ)) ≤ π p ∧ π p ≤ 2/(p : ℝ)) →
      (A.filter (event X)).card = 0 ∧
      c ≤ (∑ T ∈ (B X).powerset, if k < T.card then
        (∏ p ∈ T, π p) * (∏ p ∈ B X \ T, (1-π p)) else 0) -
        ((A.filter (event X)).card : ℝ)/A.card) ∧
(let Φ := fun t : ℝ => 1/2 + (∫ x in (0 : ℝ)..t, Real.exp (-x^2/2))/Real.sqrt (2*Real.pi)
 let l := fun X => Real.log (L X)
 ∀ (a : ℤ) (f : ℕ → ℕ) (K c A C : ℝ) (μ : ℕ → ℕ → ℝ),
   (f = (fun m => ArithmeticFunction.cardFactors m) ∨
    f = (fun m => ArithmeticFunction.cardDistinctFactors m)) →
   0 < K → 0 < c → 1 ≤ c*K → 0 < A → 0 < C →
   let u := fun X => K*Real.log (l X)
   let y := fun X : ℕ => (X : ℝ)^((1:ℝ)/u X)
   let small := fun X (m : ℕ) =>
     f (∏ p ∈ m.primeFactors, if (p : ℝ) ≤ y X then p^(padicValNat p m) else 1)
   let prob := fun X (F : ℕ → Prop) =>
     (((S a X).filter (fun p => F (n a p))).card : ℝ)/(S a X).card
   let model := fun X (E : Set ℕ) => ∑' i : ℕ, if i ∈ E then μ X i else 0
   (∀ᶠ X : ℕ in Filter.atTop,
     (S a X).Nonempty ∧ (∀ i, 0 ≤ μ X i) ∧ HasSum (μ X) 1 ∧
     (∀ E : Set ℕ, |prob X (fun m => small X m ∈ E) - model X E| ≤
       C*(Real.exp (-c*u X)+(L X)^(-A))) ∧
     (∀ t : ℝ, let b := Real.log (Real.log (y X))
               |model X {i | (i : ℝ) ≤ b+t*Real.sqrt b} - Φ t| ≤ C/Real.sqrt (l X))) →
   ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in Filter.atTop, ∀ t : ℝ,
     |prob X (fun m => (f m : ℝ) ≤ l X+t*Real.sqrt (l X)) - Φ t| ≤
       D*(1+Real.log (l X))/Real.sqrt (l X))) := by
  classical
  exact ⟨FI227.arith, FI227.consts.1, FI227.consts.2.1, FI227.consts.2.2,
    FI227.titch, FI227.events, FI227.normal⟩
