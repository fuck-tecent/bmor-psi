import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Core

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Gauss.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27

open Finset
open scoped ComplexConjugate

variable {q : ℕ} [NeZero q]

noncomputable def quadComplete (a b k : ZMod q) : ℂ :=
  ∑ x : ZMod q, ZMod.stdAddChar (k * (a*x^2 + b*x))

lemma quadComplete_vanish (a b k t : ZMod q) (hat : a*t = 0) (ht : k*(b*t) ≠ 0) :
    quadComplete a b k = 0 := by
  have hχ : ZMod.stdAddChar (k*(b*t)) ≠ 1 :=
    fun h => ht (((ZMod.isPrimitive_stdAddChar q).zmod_char_eq_one_iff q _).mp h)
  have hmul : quadComplete a b k * ZMod.stdAddChar (k*(b*t)) = quadComplete a b k := by
    unfold quadComplete
    rw [Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight t)
    intro x
    rw [← AddChar.map_add_eq_mul]
    change ZMod.stdAddChar _ = ZMod.stdAddChar (k * (a*(x+t)^2 + b*(x+t)))
    apply congrArg ZMod.stdAddChar
    linear_combination -k * (2*x+t) * hat
  by_contra hn
  exact hχ (mul_left_cancel₀ hn (hmul.trans (mul_one _).symm))

lemma firstGauss_zero (P : Params) (k : ZMod q) (hk : IsUnit k) (h : ¬q.Coprime P.D) :
    quadComplete (P.a : ZMod q) 1 k = 0 := by
  obtain ⟨p,hp,hpq,hpD⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hq : 0 < q := NeZero.pos q
  apply quadComplete_vanish _ _ _ ((q/p : ℕ) : ZMod q)
  · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    obtain ⟨m,hm⟩ := P.hbad p hp hpD
    exact ⟨m, by rw [hm,mul_right_comm p m (q/p),Nat.mul_div_cancel' hpq]⟩
  · rw [one_mul, ne_eq, hk.mul_right_eq_zero, ZMod.natCast_eq_zero_iff]
    exact fun hd => (Nat.not_le.mpr (Nat.div_lt_self hq hp.one_lt))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hq hpq) hp.pos) hd)

lemma norm_quadComplete (a b k : ZMod q) (h : IsUnit (2 * k * a)) :
    ‖quadComplete a b k‖ = Real.sqrt q := by
  let f := fun x : ZMod q => ZMod.stdAddChar (k*(a*x^2+b*x))
  have hs : quadComplete a b k * conj (quadComplete a b k) = (q : ℂ) := by
    calc
      _ = ∑ y : ZMod q, ∑ t : ZMod q, f (y+t) * conj (f y) := by
        change (∑ x, f x) * conj (∑ y, f y) = _
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        exact (Fintype.sum_equiv (Equiv.addLeft y)
          (fun t => f (y+t)*conj (f y)) (fun x => f x*conj (f y)) (fun _ => rfl)).symm
      _ = ∑ t : ZMod q, f t * (∑ y : ZMod q, ZMod.stdAddChar (y*((2*k*a)*t))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp [f]
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        apply congrArg ZMod.stdAddChar
        ring
      _ = (q : ℂ) := by
        simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), h.mul_right_eq_zero]
        rw [Finset.sum_eq_single 0]
        · simp [f, ZMod.card]
        · intro t _ ht
          simp [ht]
        · simp
  rw [Complex.mul_conj'] at hs
  have hr : ‖quadComplete a b k‖ ^ 2 = (q : ℝ) := by exact_mod_cast hs
  rw [← hr, Real.sqrt_sq (norm_nonneg _)]

omit [NeZero q] in
lemma goodUnits (P : Params) (h : q.Coprime P.D) :
    IsUnit (2 : ZMod q) ∧ IsUnit (P.a : ZMod q) ∧ IsUnit (P.b : ZMod q) ∧
    IsUnit (P.A : ZMod q) := by
  have u (x : ℕ) (hx : x ∣ P.a * P.b * P.A) : IsUnit (x : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.coprime_of_dvd fun p hp hd he =>
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt he (P.hsupp p hp (dvd_trans hd hx)) h
  have h2 : IsUnit ((2:ℕ) : ZMod q) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (h.symm.of_dvd_left (P.hsmall _ Nat.prime_two (by decide)))
  exact ⟨by simpa using h2, u _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
    u _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _), u _ (dvd_mul_left _ _)⟩

noncomputable def pairComplete (x y k : ZMod q) : ℂ := by
  classical
  exact ∑ n : ZMod q, if IsUnit (x+n) ∧ IsUnit (y+n) then ZMod.stdAddChar (k*n) else 0

private def red (p : ℕ) (x : ZMod q) : ZMod p := (x.val : ZMod p)

private lemma red_add {p : ℕ} (hp : p ∣ q) (x y : ZMod q) :
    red p (x+y) = red p x + red p y := by
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val, red] using
    (ZMod.castHom hp (ZMod p)).map_add x y

private lemma red_sub {p : ℕ} (hp : p ∣ q) (x y : ZMod q) :
    red p (x-y) = red p x - red p y := by
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val, red] using
    (ZMod.castHom hp (ZMod p)).map_sub x y

private lemma red_nat {p m : ℕ} (hp : p ∣ q) (hm : p ∣ m) : red p (m : ZMod q) = 0 := by
  rw [red, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := hp), map_natCast,
    ZMod.natCast_eq_zero_iff]
  exact hm

private lemma unit_iff_red (x : ZMod q) :
    IsUnit x ↔ ∀ p ∈ q.primeFactors, red p x ≠ 0 := by
  have hc : IsUnit x ↔ x.val.Coprime q := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime x.val q
  rw [hc]
  constructor
  · intro h p hp he
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.not_coprime_of_dvd_of_dvd hp'.one_lt
      ((ZMod.natCast_eq_zero_iff _ _).mp he) hd h
  · intro h
    exact Nat.coprime_of_dvd fun p hp hv hd => h p
      (Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne _⟩) ((ZMod.natCast_eq_zero_iff _ _).mpr hv)

private noncomputable def mask (x y n : ZMod q) (p : ℕ) : ℂ :=
  if red p (x+n) = 0 ∨ red p (y+n) = 0 then -1 else 0

private lemma pairExpand (x y k : ZMod q) :
    pairComplete x y k =
      ∑ S ∈ q.primeFactors.powerset,
        ∑ n : ZMod q, ZMod.stdAddChar (k*n) * ∏ p ∈ S, mask x y n p := by
  classical
  rw [Finset.sum_comm]
  unfold pairComplete
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum, ← Finset.prod_one_add]
  by_cases h : IsUnit (x+n) ∧ IsUnit (y+n)
  · rw [ite_eq_left h, Finset.prod_eq_one, mul_one]
    intro p hp
    simp [mask, (unit_iff_red _).mp h.1 p hp, (unit_iff_red _).mp h.2 p hp]
  · rw [ite_eq_right h]
    obtain ⟨p,hp,hz⟩ : ∃ p ∈ q.primeFactors, red p (x+n) = 0 ∨ red p (y+n) = 0 := by
      by_contra! he
      exact h ⟨(unit_iff_red _).mpr fun p hp => (he p hp).1,
        (unit_iff_red _).mpr fun p hp => (he p hp).2⟩
    rw [Finset.prod_eq_zero hp (by simp [mask,hz]), mul_zero]

private lemma maskSum_zero (x y k : ZMod q) (hk : IsUnit k)
    {S : Finset ℕ} (hS : S ⊆ q.primeFactors) (h : ¬(S = q.primeFactors ∧ Squarefree q)) :
    (∑ n : ZMod q, ZMod.stdAddChar (k*n) * ∏ p ∈ S, mask x y n p) = 0 := by
  let m := ∏ p ∈ S, p
  have hmq : m ∣ q := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hS)
      (Nat.prod_primeFactors_dvd q)
  have hmq' : ¬ q ∣ m := by
    intro hd
    have he : m = q := Nat.dvd_antisymm hmq hd
    have hpf : m.primeFactors = S :=
      Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
    rw [he] at hpf
    apply h
    refine ⟨hpf.symm, ?_⟩
    have he' : (∏ p ∈ q.primeFactors, p) = q := by rw [hpf]; exact he
    exact he' ▸ Nat.squarefree_prod_primeFactors q
  have hχ : ZMod.stdAddChar (k*(m : ZMod q)) ≠ 1 := by
    rw [ne_eq, (ZMod.isPrimitive_stdAddChar q).zmod_char_eq_one_iff q _,
      hk.mul_right_eq_zero, ZMod.natCast_eq_zero_iff]
    exact hmq'
  have hperiod (n : ZMod q) :
      (∏ p ∈ S, mask x y (n + (m : ZMod q)) p) = ∏ p ∈ S, mask x y n p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpd : p ∣ q := (Nat.mem_primeFactors.mp (hS hp)).2.1
    have hpm : p ∣ m := Finset.dvd_prod_of_mem (fun i => i) hp
    unfold mask
    rw [← add_assoc, ← add_assoc, red_add hpd (x+n), red_add hpd (y+n),
      red_nat hpd hpm, add_zero, add_zero]
  have hmul :
      (∑ n : ZMod q, ZMod.stdAddChar (k*n) * ∏ p ∈ S, mask x y n p) *
        ZMod.stdAddChar (k*(m : ZMod q)) =
      (∑ n : ZMod q, ZMod.stdAddChar (k*n) * ∏ p ∈ S, mask x y n p) := by
    rw [Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.addRight (m : ZMod q))
    intro n
    simp only [Equiv.coe_addRight, hperiod, mul_add, AddChar.map_add_eq_mul]
    ring
  by_contra hn
  exact hχ (mul_left_cancel₀ hn (hmul.trans (mul_one _).symm))

lemma pairComplete_nonsquarefree (x y k : ZMod q) (hk : IsUnit k) (hq : ¬Squarefree q) :
    pairComplete x y k = 0 := by
  rw [pairExpand]
  exact Finset.sum_eq_zero fun _ hS => maskSum_zero x y k hk
    (Finset.mem_powerset.mp hS) (fun h => hq h.2)

private lemma red_ext (h : Squarefree q) (u v : ZMod q)
    (he : ∀ p ∈ q.primeFactors, red p u = red p v) : u = v := by
  have hd : q ∣ (u-v).val := by
    by_cases hz : (u-v).val = 0
    · rw [hz]; exact dvd_zero _
    have hs : q.primeFactors ⊆ (u-v).val.primeFactors := by
      intro p hp
      obtain ⟨hp',hpd,_⟩ := Nat.mem_primeFactors.mp hp
      refine Nat.mem_primeFactors.mpr ⟨hp',?_,hz⟩
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      change red p (u-v) = 0
      rw [red_sub hpd, he _ hp, sub_self]
    simpa only [Nat.prod_primeFactors_of_squarefree h] using
      (Nat.prod_primeFactors_dvd_iff hz).mpr hs
  have he' := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [ZMod.natCast_zmod_val] at he'
  exact sub_eq_zero.mp he'

private lemma card_mask_support (x y : ZMod q) (h : Squarefree q) :
    (Finset.univ.filter (fun n : ZMod q =>
      (∏ p ∈ q.primeFactors, mask x y n p) ≠ 0)).card ≤ 2 ^ q.primeFactors.card := by
  let code (n : ZMod q) := q.primeFactors.filter fun p => red p (x+n) = 0
  have hor (n : ZMod q) (hn : (∏ p ∈ q.primeFactors, mask x y n p) ≠ 0)
      (p : ℕ) (hp : p ∈ q.primeFactors) : red p (x+n) = 0 ∨ red p (y+n) = 0 := by
    by_contra hno
    exact hn (Finset.prod_eq_zero hp (by simp [mask,hno]))
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn code
  · intro n _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro n hn m hm he
    apply red_ext h
    intro p hp
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    have hiff : red p (x+n) = 0 ↔ red p (x+m) = 0 := by
      simpa only [code, Finset.mem_filter, hp, true_and] using
        (show p ∈ code n ↔ p ∈ code m by rw [he])
    by_cases hx : red p (x+n) = 0
    · have hh := hx.trans (hiff.mp hx).symm
      rw [red_add hd, red_add hd] at hh
      exact add_left_cancel hh
    · have hy := (hor _ (Finset.mem_filter.mp hn).2 _ hp).resolve_left hx
      have hy' := (hor _ (Finset.mem_filter.mp hm).2 _ hp).resolve_left (mt hiff.mpr hx)
      have hh := hy.trans hy'.symm
      rw [red_add hd, red_add hd] at hh
      exact add_left_cancel hh

lemma norm_pairComplete_le (x y k : ZMod q) (hk : IsUnit k) :
    ‖pairComplete x y k‖ ≤ (2 : ℝ) ^ q.primeFactors.card := by
  by_cases hq : Squarefree q
  swap
  · rw [pairComplete_nonsquarefree x y k hk hq, norm_zero]
    positivity
  rw [pairExpand, Finset.sum_eq_single q.primeFactors]
  · let S := Finset.univ.filter (fun n : ZMod q =>
      (∏ p ∈ q.primeFactors, mask x y n p) ≠ 0)
    let f := fun n : ZMod q => ZMod.stdAddChar (k*n) * ∏ p ∈ q.primeFactors, mask x y n p
    change ‖∑ n, f n‖ ≤ _
    have hr : (∑ n ∈ S, f n) = ∑ n, f n := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro n hn hno
      simp only [S, Finset.mem_filter, hn, true_and, not_ne_iff] at hno
      simp [f,hno]
    rw [← hr]
    calc
      _ ≤ ∑ n ∈ S, ‖f n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S, (1:ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [show f n = ZMod.stdAddChar (k*n) * ∏ p ∈ q.primeFactors, mask x y n p from rfl,
          norm_mul, AddChar.norm_apply, one_mul, norm_prod]
        apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        intro p _
        unfold mask
        split_ifs <;> simp
      _ = (S.card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast card_mask_support x y hq
  · exact fun S hs he => maskSum_zero x y k hk (Finset.mem_powerset.mp hs)
      (fun h => he h.1)
  · simp

noncomputable def primeComplete (P : Params) (t k : ZMod q) : ℂ := by
  classical
  exact ∑ n : ZMod q, if IsUnit ((P.c : ZMod q) + P.D*n) ∧
    IsUnit ((P.c' : ZMod q) + P.D*(n-P.A*t)) then ZMod.stdAddChar (k*n) else 0

lemma primeComplete_estimates (P : Params) (t k : ZMod q) (hk : IsUnit k)
    (h : q.Coprime P.D) :
    ‖primeComplete P t k‖ ≤ (2 : ℝ) ^ q.primeFactors.card ∧
    (¬Squarefree q → primeComplete P t k = 0) := by
  classical
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr h.symm
  let x : ZMod q := ↑(u⁻¹) * (P.c : ZMod q)
  let y : ZMod q := ↑(u⁻¹) * (P.c' : ZMod q) - P.A*t
  have he : primeComplete P t k = pairComplete x y k := by
    unfold primeComplete pairComplete
    refine Finset.sum_congr rfl fun n _ => ?_
    have hx : (P.c : ZMod q) + P.D*n = (u : ZMod q)*(x+n) := by
      dsimp only [x]
      rw [mul_add, ← mul_assoc, Units.mul_inv, one_mul, hu]
    have hy : (P.c' : ZMod q) + P.D*(n-P.A*t) = (u : ZMod q)*(y+n) := by
      dsimp only [y]
      rw [mul_add, mul_sub (u : ZMod q), ← mul_assoc (u : ZMod q), Units.mul_inv, one_mul, hu]
      ring
    simp only [hx, hy, u.isUnit.mul_left_iff]
  rw [he]
  exact ⟨norm_pairComplete_le _ _ _ hk, pairComplete_nonsquarefree _ _ _ hk⟩

noncomputable def arcNumerator (P : Params) (t k : ZMod q) : ℂ :=
  ZMod.stdAddChar (k*((P.d : ZMod q)*t^2+(P.bt : ZMod q)*t)) *
  quadComplete P.a 1 k * quadComplete P.b P.b₂ k * quadComplete P.b4 P.b₃ k *
  primeComplete P t (-k)

private lemma totientSix (P : Params) (h : q.Coprime P.D) (hs : Squarefree q) :
    ((2:ℕ)^q.primeFactors.card)^6 * q^5 ≤ q.totient^6 := by
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hphi : q.totient = ∏ p ∈ q.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hprod, Nat.div_self (NeZero.pos q), one_mul]
  have h1 : ∀ p ∈ q.primeFactors, (2:ℕ)^6 * p^5 ≤ (p-1)^6 := by
    intro p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hh : 10^12 < p := lt_of_not_ge fun he =>
      Nat.not_coprime_of_dvd_of_dvd hp'.one_lt hd (P.hsmall p hp' he) h
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^6 by decide)
    calc
      2^6 * (2^6 * p^5) = 4096 * p^5 := by ring
      _ ≤ p * p^5 := Nat.mul_le_mul_right _ (by omega)
      _ = p^6 := by ring
      _ ≤ (2*(p-1))^6 := Nat.pow_le_pow_left (by omega) _
      _ = 2^6 * (p-1)^6 := mul_pow _ _ _
  have h2 := Finset.prod_le_prod h1
  rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow, hprod,
    Finset.prod_pow, ← hphi, ← pow_mul, Nat.mul_comm 6, pow_mul] at h2

private noncomputable def root3 (n : ℕ) : ℝ := (n:ℝ)^((3:ℝ)⁻¹)

private lemma cube_root3 (n : ℕ) : (root3 n)^3 = (n:ℝ) := by
  simpa [root3] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) n)
    (show (3:ℕ) ≠ 0 by decide)

private lemma root3_pos (n : ℕ) (hn : 0 < n) : 0 < root3 n := by
  unfold root3
  positivity

private lemma coeffSix (P : Params) (h : q.Coprime P.D) (hs : Squarefree q) :
    (2:ℝ)^q.primeFactors.card / ((q.totient:ℝ)*Real.sqrt q) ≤ 1 / ((q:ℝ)*root3 q) := by
  have hq : 0 < q := NeZero.pos q
  have ht := Nat.totient_pos.mpr hq
  have hr := root3_pos q hq
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (6:ℕ) ≠ 0)).mp
  have h6 : ((2:ℝ)^q.primeFactors.card)^6 * (q:ℝ)^5 ≤ (q.totient:ℝ)^6 := by
    exact_mod_cast totientSix P h hs
  calc
    _ = ((2:ℝ)^q.primeFactors.card)^6 * (q:ℝ)^6 * ((root3 q)^3)^2 := by ring
    _ = ((2:ℝ)^q.primeFactors.card)^6 * (q:ℝ)^5 * (q:ℝ)^3 := by rw [cube_root3]; ring
    _ ≤ (q.totient:ℝ)^6 * (q:ℝ)^3 := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = (q.totient:ℝ)^6 * ((Real.sqrt q)^2)^3 := by rw [Real.sq_sqrt (by positivity)]
    _ = _ := by ring

lemma norm_arcNumerator (P : Params) (t k : ZMod q) (hk : IsUnit k)
    (h : q.Coprime P.D) :
    ‖arcNumerator P t k‖ ≤ Real.sqrt q ^ 3 * (2:ℝ)^q.primeFactors.card := by
  obtain ⟨h2,ha,hb,_⟩ := goodUnits P h
  have hb4 : IsUnit (P.b4 : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.coprime_of_dvd fun p hp hd he =>
      Nat.not_coprime_of_dvd_of_dvd hp.one_lt he (P.hsupp4 p hp hd) h
  have h2k := h2.mul hk
  unfold arcNumerator
  rw [norm_mul, norm_mul, norm_mul, norm_mul, AddChar.norm_apply, one_mul,
    norm_quadComplete _ _ _ (h2k.mul ha), norm_quadComplete _ _ _ (h2k.mul hb),
    norm_quadComplete _ _ _ (h2k.mul hb4)]
  rw [show Real.sqrt q ^ 3 = Real.sqrt q * Real.sqrt q * Real.sqrt q by ring]
  exact mul_le_mul_of_nonneg_left (primeComplete_estimates P t _ hk.neg h).1 (by positivity)

lemma arcNumerator_bad (P : Params) (t k : ZMod q) (hk : IsUnit k)
    (h : ¬q.Coprime P.D ∨ ¬Squarefree q) : arcNumerator P t k = 0 := by
  by_cases hd : q.Coprime P.D
  · simp only [arcNumerator, (primeComplete_estimates P t _ hk.neg hd).2
      (h.resolve_left (not_not.mpr hd)), mul_zero]
  · simp only [arcNumerator, firstGauss_zero P k hk hd, mul_zero, zero_mul]

noncomputable def arcMass (P : Params) (t : ZMod q) : ℝ :=
  (∑ k : (ZMod q)ˣ, ‖arcNumerator P t k‖) /
    ((q : ℝ)^2 * (q.totient : ℝ)^2)

lemma arcMass_bad (P : Params) (t : ZMod q) (h : ¬ q.Coprime P.D ∨ ¬ Squarefree q) :
    arcMass P t = 0 := by
  have hz (k : (ZMod q)ˣ) : arcNumerator P t k = 0 := arcNumerator_bad P t _ k.isUnit h
  simp [arcMass,hz]

private lemma arcMass_le (P : Params) (t : ZMod q) :
    arcMass P t ≤ 1 / ((q:ℝ) * root3 q) := by
  have hq : 0 < q := NeZero.pos q
  have ht := Nat.totient_pos.mpr hq
  have hr := root3_pos q hq
  by_cases h : q.Coprime P.D ∧ Squarefree q
  swap
  · rw [arcMass_bad P t (not_and_or.mp h)]
    positivity
  have hqp : 0 < (q : ℝ) := by positivity
  have hφp : 0 < (q.totient : ℝ) := by positivity
  have hs : 0 < Real.sqrt q := by positivity
  apply le_trans _ (coeffSix P h.1 h.2)
  unfold arcMass
  calc
    _ ≤ (∑ _k : (ZMod q)ˣ, Real.sqrt q ^ 3 * (2:ℝ)^q.primeFactors.card) /
          ((q : ℝ)^2 * (q.totient : ℝ)^2) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ =>
          norm_arcNumerator P t _ k.isUnit h.1) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
      field_simp
      ring_nf
      rw [show Real.sqrt q ^ 4 = (q:ℝ)^2 by
        rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hqp.le]]

noncomputable def majorWeight (n : ℕ) : ℝ :=
  if n ≤ 10^12 then 0 else 1 / ((n:ℝ) * root3 n)

lemma arcMass_le_majorWeight (P : Params) (t : ZMod q) (hq : 1 < q) :
    arcMass P t ≤ majorWeight q := by
  unfold majorWeight
  split_ifs with hs
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hq.ne'
    have hb : ¬q.Coprime P.D := Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd
      (P.hsmall _ hp ((Nat.le_of_dvd (by omega) hd).trans hs))
    exact (arcMass_bad P t (.inl hb)).le
  · exact arcMass_le P t

private lemma rootStep (n : ℕ) (hn : 0 < n) :
    1 / (((n+1:ℕ):ℝ) * root3 (n+1)) ≤ 3/root3 n - 3/root3 (n+1) := by
  let r := root3 n
  let s := root3 (n+1)
  have hr : 0 < r := root3_pos n hn
  have hs : 0 < s := root3_pos _ (Nat.succ_pos _)
  have hr3 : r^3 = (n:ℝ) := cube_root3 _
  have hs3 : s^3 = ((n+1:ℕ):ℝ) := cube_root3 _
  have hd : s^3-r^3 = 1 := by rw [hs3,hr3]; push_cast; ring
  have hrs : r ≤ s := (pow_le_pow_iff_left₀ hr.le hs.le (by decide : (3:ℕ) ≠ 0)).mp
    (by linarith)
  have hu : r*s^2 + r^2*s + r^3 ≤ 3*s^3 := by
    have h1 := mul_le_mul_of_nonneg_right hrs (sq_nonneg s)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrs 2) hs.le
    linarith [pow_le_pow_left₀ hr.le hrs 3]
  have hb : r ≤ 3*s^3*(s-r) := by
    calc
      r = (r*s^2+r^2*s+r^3)*(s-r) := by linear_combination -r*hd
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hrs)
  change 1 / (((n+1:ℕ):ℝ) * s) ≤ 3/r - 3/s
  rw [← hs3]
  field_simp
  linarith

private lemma tail_from (Q : ℕ) (hQ : 10^12 ≤ Q) :
    (∑ n ∈ Ioc (10^12) Q, majorWeight n) ≤ 3 / 10000 - 3 / root3 Q := by
  refine Nat.le_induction ?_ ?_ Q hQ
  · have he : root3 (10^12) = 10000 := by
      have hp := root3_pos (10^12) (by decide)
      apply le_antisymm
      · apply (pow_le_pow_iff_left₀ hp.le (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
        rw [cube_root3]
        norm_num
      · apply (pow_le_pow_iff_left₀ (by positivity) hp.le (by decide : (3:ℕ) ≠ 0)).mp
        rw [cube_root3]
        norm_num
    rw [Ioc_self, sum_empty, he, sub_self]
  · intro n hn ih
    rw [sum_Ioc_succ_top hn]
    have hd : majorWeight (n+1) ≤ 3 / root3 n - 3 / root3 (n+1) := by
      rw [majorWeight, ite_eq_right (show ¬ n+1 ≤ 10^12 by omega)]
      exact rootStep n (by omega)
    linarith

lemma majorWeight_sum (Q : ℕ) :
    (∑ q ∈ Ioc 1 Q, majorWeight q) ≤ 3 / 10000 := by
  have he : (∑ q ∈ Ioc (10^12) Q, majorWeight q) = ∑ q ∈ Ioc 1 Q, majorWeight q := by
    apply Finset.sum_subset
    · intro q hq
      simp only [mem_Ioc] at *
      omega
    · intro q hq hno
      simp only [mem_Ioc] at hq hno
      exact ite_eq_left (show q ≤ 10^12 by omega)
  rw [← he]
  by_cases hQ : 10^12 ≤ Q
  · have hp := root3_pos Q (by omega)
    exact (tail_from _ hQ).trans (sub_le_self _ (by positivity))
  · rw [Ioc_eq_empty_of_le (by omega : Q ≤ 10^12), sum_empty]
    norm_num

noncomputable def arcMean (P : Params) (n : ℕ) : ℝ :=
  if h : n = 0 then 0 else
    letI : NeZero n := ⟨h⟩
    (∑ t : ZMod n, arcMass P t) / (n:ℝ)

lemma arcMean_spec (P : Params) :
    arcMean P q = (∑ t : ZMod q, arcMass P t) / (q:ℝ) := by
  simp [arcMean, NeZero.ne q]

theorem majorTail (P : Params) (Q : ℕ) :
    (∑ n ∈ Ioc 1 Q, arcMean P n) ≤ 3 / 10000 := by
  apply le_trans _ (majorWeight_sum Q)
  apply Finset.sum_le_sum
  intro n hn
  have h1 := (Finset.mem_Ioc.mp hn).1
  have hn' : 0 < n := by omega
  have : NeZero n := ⟨hn'.ne'⟩
  rw [arcMean_spec, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _t : ZMod n, majorWeight n := Finset.sum_le_sum fun t _ =>
      arcMass_le_majorWeight P t h1
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

noncomputable def arcCoeff (P : Params) (n : ℕ) : ℂ :=
  if h : n = 0 then 0 else
    letI : NeZero n := ⟨h⟩
    (∑ t : ZMod n, ∑ k : (ZMod n)ˣ, arcNumerator P t k) /
      ((n : ℂ)^3 * (n.totient : ℂ)^2)

lemma arcCoeff_spec (P : Params) :
    arcCoeff P q = (∑ t : ZMod q, ∑ k : (ZMod q)ˣ, arcNumerator P t k) /
      ((q : ℂ)^3 * (q.totient : ℂ)^2) := by
  simp [arcCoeff, NeZero.ne q]

lemma arcCoeff_one (P : Params) : arcCoeff P 1 = 1 := by
  have hu (x : ZMod 1) : IsUnit x := by rw [Subsingleton.elim x 1]; exact isUnit_one
  have hz (x : ZMod 1) : ZMod.stdAddChar x = 1 := by
    rw [Subsingleton.elim x 0, AddChar.map_zero_eq_one]
  rw [arcCoeff_spec]
  simp only [arcNumerator, primeComplete, quadComplete, hu, hz, and_self, ite_true]
  simp

lemma norm_arcCoeff_le (P : Params) : ‖arcCoeff P q‖ ≤ arcMean P q := by
  rw [arcCoeff_spec, arcMean_spec, norm_div, norm_mul, norm_pow, norm_pow,
    Complex.norm_natCast, Complex.norm_natCast]
  unfold arcMass
  rw [← Finset.sum_div, div_div]
  have hh : (q : ℝ)^3 * (q.totient : ℝ)^2 =
      (q : ℝ)^2 * (q.totient : ℝ)^2 * q := by ring
  rw [hh]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => norm_sum_le _ _)

theorem majorSeries_close (P : Params) (Q : ℕ) (hQ : 1 ≤ Q) :
    ‖(∑ n ∈ Icc 1 Q, arcCoeff P n) - 1‖ ≤ 3 / 10000 := by
  rw [Finset.Icc_eq_cons_Ioc hQ, Finset.sum_cons, arcCoeff_one, add_sub_cancel_left]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (majorTail P Q)
  refine Finset.sum_le_sum fun n hn => ?_
  have : NeZero n := ⟨by have := (Finset.mem_Ioc.mp hn).1; omega⟩
  exact norm_arcCoeff_le P

theorem majorSeries_pos (P : Params) (Q : ℕ) (hQ : 1 ≤ Q) :
    9997 / 10000 ≤ (∑ n ∈ Icc 1 Q, arcCoeff P n).re := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (majorSeries_close P Q hQ))).1
  rw [Complex.sub_re, Complex.one_re] at h
  linarith

end Q27
