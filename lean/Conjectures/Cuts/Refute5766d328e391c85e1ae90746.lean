import Mathlib

open Finset Filter
open scoped Classical Topology

namespace Gn27Shift

noncomputable section

def good (m : ℕ) [NeZero m] (t : ℕ) : Finset (ZMod m) :=
  univ.filter fun a => IsUnit a ∧ IsUnit ((t : ZMod m) - a)

def C (m : ℕ) [NeZero m] (t : ℕ) : ℝ := (good m t).card

lemma C_pos (m : ℕ) [NeZero m] : 0 < C m 0 := by
  unfold C
  exact_mod_cast card_pos.mpr (show (good m 0).Nonempty from ⟨1, by simp [good]⟩)

lemma C_mul {p m : ℕ} [NeZero p] [NeZero m] (h : p.Coprime m) (t : ℕ) :
    C (p*m) t = C p t * C m t := by
  let e := ZMod.chineseRemainder h
  have he : (good (p*m) t).map e.toEquiv.toEmbedding = good p t ×ˢ good m t := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [mem_map_equiv]
    change e.symm (e x) ∈ good (p*m) t ↔ e x ∈ good p t ×ˢ good m t
    rw [e.symm_apply_apply]
    simp only [good, mem_product, mem_filter, mem_univ, true_and]
    rw [← isUnit_map_iff e x, ← isUnit_map_iff e ((t : ZMod (p*m)) - x),
      map_sub, map_natCast, Prod.isUnit_iff, Prod.isUnit_iff]
    simp [and_assoc, and_left_comm]
  have hc := congrArg Finset.card he
  rw [card_map, card_product] at hc
  unfold C
  exact_mod_cast hc

lemma prime_step (p : ℕ) [NeZero p] (hp : p.Prime) (h2 : p ≠ 2) :
    (1 + 1 / (p : ℝ)) * C p 2 ≤ C p 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hsub : good p 2 ⊂ good p 0 := by
    constructor
    · intro x hx
      have hu := (mem_filter.mp hx).2.1
      exact mem_filter.mpr ⟨mem_univ _, hu, by rw [Nat.cast_zero, zero_sub]; exact hu.neg⟩
    · intro hall
      have hu := (ZMod.isUnit_iff_coprime 2 p).mpr
        ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2))
      have hmem := hall (show ((2:ℕ) : ZMod p) ∈ good p 0 from
        mem_filter.mpr ⟨mem_univ _, hu, by rw [Nat.cast_zero, zero_sub]; exact hu.neg⟩)
      have hb := (mem_filter.mp hmem).2.2
      rw [sub_self] at hb
      exact hb.ne_zero rfl
  have hc : C p 2 + 1 ≤ C p 0 := by
    unfold C
    exact_mod_cast (show (good p 2).card + 1 ≤ (good p 0).card from card_lt_card hsub)
  have hk : C p 2 ≤ p := by
    unfold C
    exact_mod_cast ((card_le_univ (good p 2)).trans_eq (ZMod.card p))
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [add_mul, one_mul, one_div, inv_mul_eq_div]
  exact (add_le_add_right ((div_le_one hp').mpr hk) _).trans hc

lemma modulus_aux (s : Finset Nat.Primes) (h : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∉ s) :
    ∃ m : ℕ, ∃ _hm : NeZero m, m = (∏ p ∈ s, (p:ℕ)) ∧
      (1 + ∑ p ∈ s, (1 / p : ℝ)) * C m 2 ≤ C m 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, inferInstance, by simp, ?_⟩
    have ht : ((2 : ℕ) : ZMod 1) = ((0 : ℕ) : ZMod 1) := Subsingleton.elim _ _
    simp only [sum_empty, add_zero, one_mul, C, good, ht, le_refl]
  | @insert p s hps ih =>
    have hnot : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∉ s := fun e => h (mem_insert_of_mem e)
    obtain ⟨m, hm, he, hi⟩ := ih hnot
    have hp := p.property
    have h2 : (p:ℕ) ≠ 2 := fun eq => h (mem_insert.mpr (Or.inl (Subtype.ext eq.symm)))
    have cop : Nat.Coprime (p:ℕ) m := by
      rw [he, Nat.coprime_prod_right_iff]
      intro q hq
      exact (Nat.coprime_primes hp q.property).mpr
        (fun eq => hps ((Subtype.ext eq : p = q).symm ▸ hq))
    let : NeZero (p:ℕ) := ⟨hp.ne_zero⟩
    refine ⟨p.val*m, inferInstance, by rw [prod_insert hps, he], ?_⟩
    rw [sum_insert hps, C_mul cop, C_mul cop]
    have hs : 0 ≤ ∑ q ∈ s, (1 / q : ℝ) := by positivity
    have hle := mul_nonneg (show 0 ≤ 1 / (p:ℝ) by positivity) hs
    have hpos (n : ℕ) [NeZero n] (t : ℕ) : 0 ≤ C n t := Nat.cast_nonneg _
    calc
      _ ≤ ((1 + 1 / (p:ℝ)) * C p.val 2) *
          ((1 + ∑ q ∈ s, (1 / q : ℝ)) * C m 2) := by
            rw [mul_mul_mul_comm]
            exact mul_le_mul_of_nonneg_right (by linarith)
              (mul_nonneg (hpos _ _) (hpos _ _))
      _ ≤ _ := mul_le_mul (prime_step _ hp h2) hi
        (mul_nonneg (by linarith) (hpos _ _)) (hpos _ _)

lemma modulus : ∃ m : ℕ, ∃ _hm : NeZero m, 5625 * C m 2 < C m 0 := by
  by_contra! H
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := 5626) (fun p => by simp only [Pi.zero_apply]; positivity)
  intro s
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  obtain ⟨m, hm, _, hi⟩ := modulus_aux (s.erase two) (notMem_erase _ _)
  have hc : 0 < C m 2 := by linarith [H m hm, C_pos m]
  have hb := (mul_le_mul_iff_left₀ hc).mp (hi.trans (H m hm))
  by_cases h : two ∈ s
  · rw [← sum_erase_add _ _ h]
    have ht : (1 / two : ℝ) = 1 / 2 := by norm_num [two]
    linarith
  · rw [erase_eq_of_notMem h] at hb
    linarith

def ps (k N : ℕ) : Finset ℕ := (Ioc k N).filter Nat.Prime

variable {m : ℕ} [NeZero m]

def fiber (s : Finset ℕ) (a : ZMod m) := s.filter fun p : ℕ => (p : ZMod m) = a

def scale (N : ℕ) := Real.log N / N

lemma scale_zero : Tendsto scale atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

def density (a : ZMod m) : ℝ := if IsUnit a then (m.totient : ℝ)⁻¹ else 0

lemma fiber_zero (a : ZMod m) :
    Tendsto (fun N => ((fiber (ps 0 N) a).card : ℝ) * scale N) atTop (𝓝 (density a)) := by
  unfold density
  split_ifs with ha
  · have hcop := (ZMod.isUnit_iff_coprime a.val m).mp (by simpa using ha)
    have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop hcop).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr fun N => ?_
    have he (p : ℕ) : p ≡ a.val [MOD m] ↔ (p : ZMod m) = a := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    simp only [Function.comp_apply, Nat.floor_natCast, fiber, ps, filter_filter, he,
      scale, mul_div_assoc]
  · have hsmall (p N : ℕ) (hp : p ∈ fiber (ps 0 N) a) : p ≤ m := by
      obtain ⟨hp', he⟩ := mem_filter.mp hp
      have hprime := (mem_filter.mp hp').2
      have hd : p ∣ m := by
        by_contra hnd
        exact ha (he ▸ (ZMod.isUnit_iff_coprime p m).mpr (hprime.coprime_iff_not_dvd.mpr hnd))
      exact Nat.le_of_dvd (NeZero.pos m) hd
    have h := scale_zero.const_mul ((fiber (ps 0 m) a).card : ℝ)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop m] with N hN
    have heq : fiber (ps 0 m) a = fiber (ps 0 N) a := by
      ext p
      constructor
      · simp only [fiber, ps, mem_filter, mem_Ioc]
        rintro ⟨⟨⟨hp, hpm⟩, hh⟩, he⟩
        exact ⟨⟨⟨hp, hpm.trans hN⟩, hh⟩, he⟩
      · intro hp
        have hpm := hsmall p N hp
        simp only [fiber, ps, mem_filter, mem_Ioc] at hp ⊢
        exact ⟨⟨⟨hp.1.1.1, hpm⟩, hp.1.2⟩, hp.2⟩
    rw [heq]

lemma fiber_lim (k : ℕ) (a : ZMod m) :
    Tendsto (fun N => ((fiber (ps k N) a).card : ℝ) * scale N) atTop (𝓝 (density a)) := by
  have h := (fiber_zero a).sub (scale_zero.const_mul ((fiber (ps 0 k) a).card : ℝ))
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop k] with N hN
  have he : fiber (ps 0 N) a = fiber (ps 0 k) a ∪ fiber (ps k N) a := by
    unfold fiber ps
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le k) hN, filter_union, filter_union]
  have hd : Disjoint (fiber (ps 0 k) a) (fiber (ps k N) a) := by
    simp only [disjoint_left, fiber, ps, mem_filter, mem_Ioc]
    exact fun p hp hp' => (not_lt_of_ge hp.1.1.2) hp'.1.1.1
  rw [he, card_union_of_disjoint hd, Nat.cast_add]
  ring

def pairs (s : Finset ℕ) (r : ZMod m) :=
  (s ×ˢ s).filter fun x : ℕ × ℕ => (x.1 : ZMod m) + x.2 = r

lemma pair_count (s : Finset ℕ) (r : ZMod m) :
    (pairs s r).card = ∑ a : ZMod m, (fiber s a).card * (fiber s (r-a)).card := by
  rw [card_eq_sum_card_fiberwise (t := univ) (f := fun x : ℕ × ℕ => (x.1 : ZMod m))
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_product]
  congr 1
  ext ⟨p,q⟩
  simp only [pairs, fiber, mem_filter, mem_product, eq_sub_iff_add_eq, add_comm (q : ZMod m)]
  grind

lemma pairs_lim (m : ℕ) [NeZero m] (k t : ℕ) :
    Tendsto (fun N => ((pairs (ps k N) (t : ZMod m)).card : ℝ) * scale N ^ 2)
      atTop (𝓝 (C m t * ((m.totient : ℝ)⁻¹)^2)) := by
  have h := tendsto_finsetSum (univ : Finset (ZMod m))
    (fun a _ => (fiber_lim k a).mul (fiber_lim k ((t : ZMod m) - a)))
  have he : (∑ a : ZMod m, density a * density ((t : ZMod m) - a)) =
      C m t * ((m.totient : ℝ)⁻¹)^2 := by
    unfold C good
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    unfold density
    split_ifs <;> simp_all [sq]
  rw [he] at h
  refine h.congr fun N => ?_
  rw [pair_count, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Nat.cast_mul]
  ring

def wt (d : ℕ) : ℚ :=
  if d ≤ 16 then (1 - (d:ℚ)^2)/(1+(d:ℚ)^2)^4 else 0

lemma wt_bound (x n : ℕ) :
    wt (Nat.dist x n) ≤ (if x = n then 1 else 0) -
      (if x + 2 = n then 1 else 0) / 625 := by
  by_cases h : x = n
  · subst n
    norm_num [wt, Nat.dist]
  by_cases h2 : x + 2 = n
  · subst n
    have hd : Nat.dist x (x+2) = 2 := by unfold Nat.dist; omega
    norm_num [hd, wt]
  rw [ite_eq_right h, ite_eq_right h2, zero_div, sub_zero]
  unfold wt
  split
  · have hd : 1 ≤ Nat.dist x n := by unfold Nat.dist; omega
    have hr : (1 : ℚ) ≤ Nat.dist x n := by exact_mod_cast hd
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  · exact le_rfl

def pool (n : ℕ) := (Ico 3 n).filter Nat.Prime

def reps (n d : ℕ) :=
  ((pool n) ×ˢ (pool n)).filter fun x : ℕ × ℕ => x.1 + x.2 + d = n

lemma compare (n : ℕ)
    (h : 0 < ∑ p ∈ pool n, ∑ q ∈ pool n, wt (Nat.dist (p+q) n)) :
    (reps n 2).card ≤ 625 * (reps n 0).card := by
  let S := pool n ×ˢ pool n
  have h' : 0 < ∑ x ∈ S, wt (Nat.dist (x.1 + x.2) n) := by
    rw [Finset.sum_product]
    exact h
  have hu := h'.trans_le (sum_le_sum fun x _ => wt_bound (x.1 + x.2) n)
  rw [sum_sub_distrib, ← Finset.sum_div, sum_boole, sum_boole] at hu
  change 0 < ((reps n 0).card : ℚ) - (reps n 2).card / 625 at hu
  exact_mod_cast (show ((reps n 2).card : ℚ) ≤ 625 * (reps n 0).card by linarith)

def targets (m N : ℕ) := (Icc 65536 (3*N)).filter
  fun n : ℕ => Even n ∧ (n : ZMod m) = 2

lemma count_by_target (S : Finset (ℕ × ℕ)) (T : Finset ℕ) (f : ℕ × ℕ → ℕ)
    (hdata : ∀ x ∈ S, f x ∈ T ∧ x ∈ reps (f x) 2) :
    S.card ≤ ∑ n ∈ T, (reps n 2).card := by
  have heq : S.filter (fun x => f x ∈ T) = S :=
    by
      apply filter_eq_self.mpr
      intro x hx
      exact (hdata x hx).1
  have hsum := sum_card_fiberwise_eq_card_filter S (T) f
  rw [heq] at hsum
  change S.card ≤ _
  rw [← hsum]
  refine sum_le_sum fun n _ => card_le_card ?_
  intro x hx
  obtain ⟨hs, rfl⟩ := mem_filter.mp hx
  exact (hdata x hs).2

lemma lower (m N k : ℕ) [NeZero m] (hk : 65536 ≤ k) :
    (pairs (ps k N) (0 : ZMod m)).card ≤
      ∑ n ∈ targets m N, (reps n 2).card := by
  let S := pairs (ps k N) (0 : ZMod m)
  let f := fun x : ℕ × ℕ => x.1 + x.2 + 2
  have hdata (x : ℕ × ℕ) (hx : x ∈ S) :
      f x ∈ targets m N ∧ x ∈ reps (f x) 2 := by
    simp only [S, pairs, ps, mem_filter, mem_product, mem_Ioc] at hx
    obtain ⟨⟨⟨⟨ha,hb⟩,hp⟩,⟨⟨hc,hd⟩,hq⟩⟩,he⟩ := hx
    have ho := (hp.odd_of_ne_two (by omega)).add_odd (hq.odd_of_ne_two (by omega))
    simp only [targets, f, mem_filter, mem_Icc, reps, pool, mem_product, mem_Ico]
    exact ⟨⟨⟨by omega, by omega⟩, ho.add even_two, by push_cast; rw [he, zero_add]⟩,
      ⟨⟨⟨⟨by omega, by omega⟩, hp⟩, ⟨⟨by omega, by omega⟩, hq⟩⟩, trivial⟩⟩
  exact count_by_target S (targets m N) f hdata

lemma upper (m N : ℕ) [NeZero m] :
    ∑ n ∈ targets m N, (reps n 0).card ≤ (pairs (ps 0 (3*N)) (2 : ZMod m)).card := by
  let S := pairs (ps 0 (3*N)) (2 : ZMod m)
  let f := fun x : ℕ × ℕ => x.1 + x.2
  calc
    _ ≤ ∑ n ∈ targets m N, (S.filter fun x => f x = n).card := by
      refine sum_le_sum fun n hn => card_le_card ?_
      intro x hx
      simp only [reps, pool, mem_filter, mem_product, mem_Ico, Nat.add_zero] at hx
      obtain ⟨⟨⟨⟨ha,hb⟩,hp⟩,⟨⟨hc,hd⟩,hq⟩⟩,he⟩ := hx
      obtain ⟨⟨_, hmax⟩, _, heq⟩ := (show (65536 ≤ n ∧ n ≤ 3*N) ∧ Even n ∧
        (n : ZMod m) = 2 by simpa only [targets, mem_filter, mem_Icc] using hn)
      simp only [S, pairs, ps, mem_filter, mem_product, mem_Ioc, f]
      exact ⟨⟨⟨⟨⟨by omega, by omega⟩, hp⟩, ⟨⟨by omega, by omega⟩, hq⟩⟩,
        by rw [← Nat.cast_add, he, heq]⟩, he⟩
    _ ≤ _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

lemma aggregate (m N : ℕ) [NeZero m]
    (h : ∀ n : ℕ, 65536 ≤ n → Even n → (reps n 2).card ≤ 625 * (reps n 0).card) :
    (pairs (ps 65536 N) (0 : ZMod m)).card ≤
      625 * (pairs (ps 0 (3*N)) (2 : ZMod m)).card := by
  refine (lower m N 65536 le_rfl).trans (le_trans ?_ (Nat.mul_le_mul_left 625 (upper m N)))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn', he, _⟩ := mem_filter.mp hn
  exact h n (mem_Icc.mp hn').1 he

lemma scale_bound (N : ℕ) (hN : 2 ≤ N) : scale N ^ 2 ≤ 9 * scale (3*N) ^ 2 := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := by linarith
  have hl : scale N ≤ 3 * scale (3*N) := by
    unfold scale
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right (Real.log_le_log hp (by linarith)) hp.le
  have h0 : 0 ≤ scale N := div_nonneg (Real.log_nonneg hn) hp.le
  exact (pow_le_pow_left₀ h0 hl 2).trans_eq (by ring)

lemma contradiction_of_bound
    (h : ∀ n : ℕ, 65536 ≤ n → Even n → (reps n 2).card ≤ 625 * (reps n 0).card) :
    False := by
  obtain ⟨m, hm, hgap⟩ := modulus
  have h3 : Tendsto (fun N : ℕ => 3*N) atTop atTop :=
    tendsto_atTop_mono (f := fun N : ℕ => N) (fun N => by omega) tendsto_id
  have hl := pairs_lim m 65536 0
  have hr := ((pairs_lim m 0 2).comp h3).const_mul 5625
  have hphi : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hlt := mul_lt_mul_of_pos_right hgap (show 0 < ((m.totient : ℝ)⁻¹)^2 by positivity)
  rw [mul_assoc] at hlt
  apply hlt.not_ge
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  simp only [Function.comp_apply, Nat.cast_zero, Nat.cast_ofNat]
  have hc : ((pairs (ps 65536 N) (0 : ZMod m)).card : ℝ) ≤
      625 * ((pairs (ps 0 (3*N)) (2 : ZMod m)).card : ℝ) := by
    exact_mod_cast aggregate m N h
  exact (mul_le_mul hc (scale_bound N hN) (sq_nonneg _) (by positivity)).trans_eq (by ring)

end
end Gn27Shift

open Gn27Shift

theorem Conjectures.Cuts.Refute5766d328e391c85e1ae90746 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let w := fun d : ℕ => if d ≤ 16 then (1 - (d:ℚ)^2)/(1+(d:ℚ)^2)^4 else 0
      ∀ a b c : ℚ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
        0 < ∑ p ∈ P, ∑ q ∈ P, w (Nat.dist (p+q) n) * (a+b*p+c*(p:ℚ)^2)^2) := by
  intro h
  apply contradiction_of_bound
  intro n hn he
  apply Gn27Shift.compare
  have h1 := h n hn he 1 0 0 (Or.inl one_ne_zero)
  simpa only [pool, wt, zero_mul, add_zero, one_pow, mul_one] using h1
