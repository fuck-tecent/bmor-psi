import Mathlib

open Finset

namespace CarryFFD

def Irs (U p : ℕ) : Finset ℕ := (Finset.Ico 1 U).filter (fun x => Nat.Coprime x p)

noncomputable def eQ (q m : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ)))

noncomputable def cM (U p : ℕ) (A B : ℕ → ℂ) (γ ξ : ℕ) : ℂ :=
  ∑ x ∈ Irs U p, ∑ y ∈ Irs U p, if (x * y) % U = γ then A x * B y *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((ξ * ((x * y) / U) : ℕ) : ℂ) / (U : ℂ))) else 0

def Dm (q : ℕ) : ℝ := (((Finset.Ico 1 q).sup (fun b => (Nat.divisors b).card) : ℕ) : ℝ)

lemma norm_eQ (q m : ℕ) : ‖eQ q m‖ = 1 := by
  unfold eQ
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))) =
    ((2 * Real.pi * ((m : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma geom_orth (N : ℕ) (hN : 0 < N) (k k' : ℕ) (hk : k < N) (hk' : k' < N) :
    ∑ ξ ∈ range N, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((ξ * k : ℕ) : ℂ) / (N : ℂ))) *
      (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((ξ * k' : ℕ) : ℂ) / (N : ℂ))))
      = if k = k' then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set w : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((k : ℂ) - (k' : ℂ)) / (N : ℂ))) with hw
  have hterm : ∀ ξ : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((ξ * k : ℕ) : ℂ) / (N : ℂ))) *
      (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((ξ * k' : ℕ) : ℂ) / (N : ℂ)))) = w ^ ξ := by
    intro ξ
    rw [← Complex.exp_conj, ← Complex.exp_add, hw, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    push_cast
    ring
  simp_rw [hterm]
  split_ifs with hkk
  · subst hkk
    have : w = 1 := by rw [hw]; simp
    simp [this]
  · have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hw1 : w ≠ 1 := by
      intro h
      rw [hw, Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      have h1 : ((k : ℂ) - (k' : ℂ)) / (N : ℂ) = (n : ℂ) := by
        rw [mul_comm (n : ℂ)] at hn
        exact mul_left_cancel₀ hpi hn
      have h2 : ((k : ℂ) - (k' : ℂ)) = (n : ℂ) * (N : ℂ) := by
        rw [div_eq_iff hN'] at h1; exact h1
      have h3 : (k : ℤ) - (k' : ℤ) = n * (N : ℤ) := by exact_mod_cast h2
      rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
      · have : n * (N : ℤ) ≤ -(N : ℤ) := by nlinarith
        omega
      · subst hn0; simp at h3; omega
      · have : n * (N : ℤ) ≥ (N : ℤ) := by nlinarith
        omega
    have hwN : w ^ N = 1 := by
      rw [hw, ← Complex.exp_nat_mul]
      have : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((k : ℂ) - (k' : ℂ)) / (N : ℂ))) =
          ((((k : ℤ) - (k' : ℤ) : ℤ)) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hw1, hwN]; simp

lemma parseval (N : ℕ) (hN : 0 < N) (h : ℕ → ℂ) :
    ∑ ξ ∈ range N, ‖∑ k ∈ range N, h k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((ξ * k : ℕ) : ℂ) / (N : ℂ)))‖ ^ 2
      = (N : ℝ) * ∑ k ∈ range N, ‖h k‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  simp_rw [← Complex.mul_conj']
  rw [Finset.mul_sum]
  calc _ = ∑ ξ ∈ range N, ∑ k ∈ range N, ∑ k' ∈ range N, (h k * (starRingEnd ℂ) (h k')) *
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((ξ * k : ℕ) : ℂ) / (N : ℂ))) *
          (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((ξ * k' : ℕ) : ℂ) / (N : ℂ))))) := by
        refine sum_congr rfl fun ξ _ => ?_
        rw [map_sum, sum_mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
        rw [map_mul]; ring
    _ = ∑ k ∈ range N, ∑ k' ∈ range N, (h k * (starRingEnd ℂ) (h k')) * ∑ ξ ∈ range N,
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((ξ * k : ℕ) : ℂ) / (N : ℂ))) *
          (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((ξ * k' : ℕ) : ℂ) / (N : ℂ))))) := by
        refine Finset.sum_comm.trans ?_
        refine sum_congr rfl fun k _ => ?_
        refine Finset.sum_comm.trans ?_
        refine sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ k ∈ range N, ∑ k' ∈ range N, (h k * (starRingEnd ℂ) (h k')) * (if k = k' then (N : ℂ) else 0) := by
        refine sum_congr rfl fun k hk => sum_congr rfl fun k' hk' => ?_
        rw [geom_orth N hN k k' (mem_range.1 hk) (mem_range.1 hk')]
    _ = _ := by
        refine sum_congr rfl fun k hk => ?_
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp only [hk, ite_true]
        ring


lemma injmod (p r c x y : ℕ) (hc : Nat.Coprime c p) (hx : x < p ^ r) (hy : y < p ^ r)
    (h : (c * x) % (p ^ r) = (c * y) % (p ^ r)) : x = y := by
  have hcU : Nat.Coprime (p ^ r) c := (Nat.Coprime.pow_right r hc).symm
  have h' : c * x ≡ c * y [MOD p ^ r] := h
  have h2 := Nat.ModEq.cancel_left_of_coprime hcU h'
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h2

lemma memIrs (p r x : ℕ) (hx : x ∈ Irs (p ^ r) p) : 1 ≤ x ∧ x < p ^ r ∧ Nat.Coprime x p := by
  simp only [Irs, mem_filter, mem_Ico] at hx
  exact ⟨hx.1.1, hx.1.2, hx.2⟩

lemma memmul (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (x y : ℕ) (hx : x ∈ Irs (p ^ r) p)
    (hy : y ∈ Irs (p ^ r) p) : (x * y) % (p ^ r) ∈ Irs (p ^ r) p := by
  obtain ⟨_, _, hx3⟩ := memIrs p r x hx
  obtain ⟨_, _, hy3⟩ := memIrs p r y hy
  have hcop : Nat.Coprime (x * y) p := Nat.Coprime.mul_left hx3 hy3
  have hndvd : ¬ p ∣ x * y := (Nat.Prime.coprime_iff_not_dvd hp).1 hcop.symm
  have hpU : p ∣ p ^ r := dvd_pow_self p (by omega)
  have hnd2 : ¬ p ∣ (x * y) % (p ^ r) := by rwa [Nat.dvd_mod_iff hpU]
  simp only [Irs, mem_filter, mem_Ico]
  refine ⟨⟨Nat.pos_of_ne_zero fun h => hnd2 (h ▸ dvd_zero p), Nat.mod_lt _ (pow_pos hp.pos r)⟩, ?_⟩
  exact ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd2).symm

lemma cardIr (p r : ℕ) : (Irs (p ^ r) p).card ≤ Nat.totient (p ^ r) := by
  rw [Nat.totient_eq_card_coprime]
  apply card_le_card
  intro x hx
  obtain ⟨_, h2, h3⟩ := memIrs p r x hx
  simp only [mem_filter, mem_range]
  exact ⟨h2, Nat.Coprime.pow_left r h3.symm⟩

lemma reindex (s : Finset ℕ) (U a : ℕ) (hU : 0 < U)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (a * x) % U = (a * y) % U → x = y)
    (f : ℕ → ℝ) (hf : ∀ ξ, 0 ≤ f ξ) : ∑ γ ∈ s, f ((a * γ) % U) ≤ ∑ ξ ∈ range U, f ξ := by
  rw [← Finset.sum_image (g := fun γ => (a * γ) % U) (fun x hx y hy h => hinj x hx y hy h)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ξ hξ
    simp only [mem_image] at hξ
    obtain ⟨γ, _, rfl⟩ := hξ
    exact mem_range.2 (Nat.mod_lt _ hU)
  · intro _ _ _; exact hf _

lemma Dm_nonneg (q : ℕ) : 0 ≤ Dm q := by unfold Dm; positivity

lemma rowBound (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (A B : ℕ → ℂ)
    (hAB : ∀ x ∈ Irs (p ^ r) p, ‖A x‖ ≤ 1 ∧ ‖B x‖ ≤ 1) (γ : ℕ) (hγ : γ ∈ Irs (p ^ r) p) :
    ∑ ξ ∈ range (p ^ r), ‖cM (p ^ r) p A B γ ξ‖ ^ 2 ≤
      ((p ^ r : ℕ) : ℝ) * (Nat.totient (p ^ r) : ℝ) * Dm (p ^ (2 * r)) := by
  have hq : p ^ (2 * r) = p ^ r * p ^ r := by rw [two_mul, pow_add]
  rw [hq]
  have hcard := cardIr p r
  have hU0 : 0 < p ^ r := pow_pos hp.pos r
  obtain ⟨hγ1, hγ2, _⟩ := memIrs p r γ hγ
  set U := p ^ r with hU
  set s := Irs U p with hs
  have hlt : ∀ x ∈ s, ∀ y ∈ s, (x * y) / U < U := by
    intro x hx y hy
    obtain ⟨_, hx2, _⟩ := memIrs p r x hx
    obtain ⟨_, hy2, _⟩ := memIrs p r y hy
    apply Nat.div_lt_of_lt_mul
    exact Nat.mul_lt_mul'' hx2 hy2
  set h : ℕ → ℂ := fun k => ∑ x ∈ s, ∑ y ∈ s, if (x * y) % U = γ ∧ (x * y) / U = k then A x * B y else 0
    with hh
  have hrep : ∀ ξ, cM U p A B γ ξ = ∑ k ∈ range U, h k *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((ξ * k : ℕ) : ℂ) / (U : ℂ))) := by
    intro ξ
    simp only [cM, hh, Finset.sum_mul]
    symm
    refine Finset.sum_comm.trans ?_
    refine sum_congr rfl fun x hx => ?_
    refine Finset.sum_comm.trans ?_
    refine sum_congr rfl fun y hy => ?_
    by_cases hc : (x * y) % U = γ
    · simp only [hc, true_and, ite_true, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp only [mem_range.2 (hlt x hx y hy), ite_true]
    · simp [hc]
  simp only [hrep]
  rw [parseval U hU0 h, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hhN : ∀ k, ‖h k‖ ≤ ∑ x ∈ s, ∑ y ∈ s,
      (if (x * y) % U = γ ∧ (x * y) / U = k then (1 : ℝ) else 0) := by
    intro k
    refine (norm_sum_le _ _).trans (sum_le_sum fun x hx =>
      (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_))
    split_ifs
    · rw [norm_mul]; exact mul_le_one₀ (hAB x hx).1 (norm_nonneg _) (hAB y hy).2
    · simp
  have hND : ∀ k ∈ range U, ∑ x ∈ s, ∑ y ∈ s,
      (if (x * y) % U = γ ∧ (x * y) / U = k then (1 : ℝ) else 0) ≤ Dm (U * U) := by
    intro k hk
    have hk' := mem_range.1 hk
    set n := γ + U * k with hn
    have hn1 : n ∈ Ico 1 (U * U) := by
      simp only [mem_Ico]
      constructor
      · omega
      · nlinarith
    have hn0 : n ≠ 0 := by omega
    have hdiv : ((n.divisors.card : ℕ) : ℝ) ≤ Dm (U * U) := by
      unfold Dm
      exact_mod_cast Finset.le_sup (f := fun b => (Nat.divisors b).card) hn1
    refine le_trans ?_ hdiv
    calc ∑ x ∈ s, ∑ y ∈ s, (if (x * y) % U = γ ∧ (x * y) / U = k then (1 : ℝ) else 0)
        ≤ ∑ x ∈ s, (if x ∈ n.divisors then (1 : ℝ) else 0) := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨hx1, _, _⟩ := memIrs p r x hx
          have key : ∀ y, (x * y) % U = γ ∧ (x * y) / U = k → x * y = n := by
            intro y hy
            rw [← Nat.mod_add_div (x * y) U, hy.1, hy.2]
          rw [Finset.sum_boole]
          split_ifs with hxd
          · have : (s.filter (fun y => (x * y) % U = γ ∧ (x * y) / U = k)).card ≤ 1 := by
              refine card_le_one.2 fun y1 hy1 y2 hy2 => ?_
              have e1 := key y1 (mem_filter.1 hy1).2
              have e2 := key y2 (mem_filter.1 hy2).2
              exact Nat.eq_of_mul_eq_mul_left (by omega) (e1.trans e2.symm)
            exact_mod_cast this
          · have : s.filter (fun y => (x * y) % U = γ ∧ (x * y) / U = k) = ∅ := by
              refine filter_eq_empty_iff.2 fun y _ hc => hxd ?_
              exact Nat.mem_divisors.2 ⟨⟨y, (key y hc).symm⟩, hn0⟩
            simp [this]
      _ = ((s.filter (fun x => x ∈ n.divisors)).card : ℝ) := by rw [Finset.sum_boole]
      _ ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast card_le_card (fun z hz => (mem_filter.1 hz).2)
  have hNsum : ∑ k ∈ range U, ∑ x ∈ s, ∑ y ∈ s,
      (if (x * y) % U = γ ∧ (x * y) / U = k then (1 : ℝ) else 0) ≤ (Nat.totient U : ℝ) := by
    calc ∑ k ∈ range U, ∑ x ∈ s, ∑ y ∈ s,
          (if (x * y) % U = γ ∧ (x * y) / U = k then (1 : ℝ) else 0)
        = ∑ x ∈ s, ∑ y ∈ s, (if (x * y) % U = γ then (1 : ℝ) else 0) := by
          refine Finset.sum_comm.trans ?_
          refine sum_congr rfl fun x hx => ?_
          refine Finset.sum_comm.trans ?_
          refine sum_congr rfl fun y hy => ?_
          by_cases hc : (x * y) % U = γ
          · simp only [hc, true_and, ite_true]
            rw [Finset.sum_ite_eq]
            simp only [mem_range.2 (hlt x hx y hy), ite_true]
          · simp [hc]
      _ ≤ ∑ x ∈ s, (1 : ℝ) := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨_, _, hx3⟩ := memIrs p r x hx
          rw [Finset.sum_boole]
          have : (s.filter (fun y => (x * y) % U = γ)).card ≤ 1 := by
            refine card_le_one.2 fun y1 hy1 y2 hy2 => ?_
            obtain ⟨_, hy12, _⟩ := memIrs p r y1 (mem_filter.1 hy1).1
            obtain ⟨_, hy22, _⟩ := memIrs p r y2 (mem_filter.1 hy2).1
            exact injmod p r x y1 y2 hx3 hy12 hy22 ((mem_filter.1 hy1).2.trans (mem_filter.1 hy2).2.symm)
          exact_mod_cast this
      _ = (s.card : ℝ) := by simp
      _ ≤ (Nat.totient U : ℝ) := by exact_mod_cast hcard
  calc ∑ k ∈ range U, ‖h k‖ ^ 2
      ≤ ∑ k ∈ range U, (∑ x ∈ s, ∑ y ∈ s,
          (if (x * y) % U = γ ∧ (x * y) / U = k then (1 : ℝ) else 0)) * Dm (U * U) := by
        refine sum_le_sum fun k hk => ?_
        rw [sq]
        exact mul_le_mul (hhN k) ((hhN k).trans (hND k hk)) (norm_nonneg _) ((norm_nonneg _).trans (hhN k))
    _ = (∑ k ∈ range U, ∑ x ∈ s, ∑ y ∈ s,
          (if (x * y) % U = γ ∧ (x * y) / U = k then (1 : ℝ) else 0)) * Dm (U * U) := by
        rw [Finset.sum_mul]
    _ ≤ (Nat.totient U : ℝ) * Dm (U * U) := mul_le_mul_of_nonneg_right hNsum (Dm_nonneg _)


lemma triple (E : ℂ) (s : Finset ℕ) (f g : ℕ → ℕ → ℂ) :
    E * (∑ x ∈ s, ∑ y ∈ s, f x y) * (∑ w ∈ s, ∑ u ∈ s, g w u) =
      ∑ x ∈ s, ∑ y ∈ s, ∑ w ∈ s, ∑ u ∈ s, E * f x y * g w u := by
  have h1 : E * (∑ x ∈ s, ∑ y ∈ s, f x y) = ∑ x ∈ s, ∑ y ∈ s, E * f x y := by
    rw [Finset.mul_sum]; exact sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  rw [h1, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun w _ => Finset.mul_sum _ _ _

lemma swap4 (s : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ g ∈ s, ∑ x ∈ s, ∑ y ∈ s, ∑ w ∈ s, ∑ u ∈ s, F g x y w u =
      ∑ x ∈ s, ∑ y ∈ s, ∑ w ∈ s, ∑ u ∈ s, ∑ g ∈ s, F g x y w u := by
  refine Finset.sum_comm.trans ?_
  refine sum_congr rfl fun x _ => ?_
  refine Finset.sum_comm.trans ?_
  refine sum_congr rfl fun y _ => ?_
  refine Finset.sum_comm.trans ?_
  refine sum_congr rfl fun w _ => ?_
  exact Finset.sum_comm

lemma expAlg (U a X W g1 k1 g2 k2 r1 s1 r2 s2 : ℕ) (hU : 0 < U) (hX : X = g1 + U * k1)
    (hW : W = g2 + U * k2) (h3 : a * g2 = r2 + U * s2) (h4 : a * g1 = r1 + U * s1) :
    eQ (U * U) (a * X * W) = eQ (U * U) (a * g1 * g2) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r2 * k1 : ℕ) : ℂ) / (U : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r1 * k2 : ℕ) : ℂ) / (U : ℂ))) := by
  have hU' : (U : ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  unfold eQ
  rw [← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨((s2 * k1 + s1 * k2 + a * k1 * k2 : ℕ) : ℤ), ?_⟩
  have hX' : (X : ℂ) = g1 + U * k1 := by exact_mod_cast hX
  have hW' : (W : ℂ) = g2 + U * k2 := by exact_mod_cast hW
  have h3' : (a : ℂ) * g2 = r2 + U * s2 := by exact_mod_cast h3
  have h4' : (a : ℂ) * g1 = r1 + U * s1 := by exact_mod_cast h4
  have key : (a : ℂ) * X * W = a * g1 * g2 + U * (r2 * k1 + r1 * k2) +
      U * U * (s2 * k1 + s1 * k2 + a * k1 * k2) := by
    linear_combination (a * W : ℂ) * hX' + (a * (g1 + U * k1) : ℂ) * hW' + (U * k1 : ℂ) * h3' +
      (U * k2 : ℂ) * h4'
  push_cast
  rw [key]
  field_simp
  ring

lemma part1 (p r a : ℕ) (hp : p.Prime) (hr : 1 ≤ r) (α₁ α₂ α₃ α₄ : ℕ → ℂ) (c : ℕ) :
    (∑ x ∈ Irs (p ^ r) p, ∑ y ∈ Irs (p ^ r) p, ∑ w ∈ Irs (p ^ r) p, ∑ u ∈ Irs (p ^ r) p,
      if (a * x * y * w * u) % (p ^ r) = c then
        α₁ x * α₂ y * α₃ w * α₄ u * eQ (p ^ (2 * r)) (a * x * y * w * u) else 0)
    = ∑ γ₁ ∈ Irs (p ^ r) p, ∑ γ₂ ∈ Irs (p ^ r) p, if (a * γ₁ * γ₂) % (p ^ r) = c then
        eQ (p ^ (2 * r)) (a * γ₁ * γ₂) * cM (p ^ r) p α₁ α₂ γ₁ ((a * γ₂) % (p ^ r)) *
          cM (p ^ r) p α₃ α₄ γ₂ ((a * γ₁) % (p ^ r)) else 0 := by
  have hq : p ^ (2 * r) = p ^ r * p ^ r := by rw [two_mul, pow_add]
  rw [hq]
  have hU0 : 0 < p ^ r := pow_pos hp.pos r
  have hmem := memmul p r hp hr
  set U := p ^ r with hU
  set s := Irs U p with hs
  symm
  have stepA : ∀ γ₁ γ₂, (if (a * γ₁ * γ₂) % U = c then
        eQ (U * U) (a * γ₁ * γ₂) * cM U p α₁ α₂ γ₁ ((a * γ₂) % U) *
          cM U p α₃ α₄ γ₂ ((a * γ₁) % U) else 0) = ∑ x ∈ s, ∑ y ∈ s, ∑ w ∈ s, ∑ u ∈ s,
      if (a * γ₁ * γ₂) % U = c then eQ (U * U) (a * γ₁ * γ₂) *
        (if (x * y) % U = γ₁ then α₁ x * α₂ y *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((((a * γ₂) % U * ((x * y) / U) : ℕ) : ℂ) / (U : ℂ)))
          else 0) *
        (if (w * u) % U = γ₂ then α₃ w * α₄ u *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((((a * γ₁) % U * ((w * u) / U) : ℕ) : ℂ) / (U : ℂ)))
          else 0) else 0 := by
    intro γ₁ γ₂
    by_cases hP : (a * γ₁ * γ₂) % U = c
    · simp only [hP, ite_true]
      unfold cM
      exact triple _ _ _ _
    · simp [hP]
  refine (sum_congr rfl fun γ₁ _ => sum_congr rfl fun γ₂ _ => stepA γ₁ γ₂).trans ?_
  refine (sum_congr rfl fun γ₁ _ => swap4 s _).trans ?_
  refine (swap4 s _).trans ?_
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl fun w hw =>
    sum_congr rfl fun u hu => ?_
  rw [Finset.sum_eq_single ((x * y) % U)]
  · rw [Finset.sum_eq_single ((w * u) % U)]
    · simp only [ite_true]
      have hmod : (a * x * y * w * u) % U = (a * ((x * y) % U) * ((w * u) % U)) % U := by
        have e : a * (x * y) * (w * u) ≡ a * ((x * y) % U) * ((w * u) % U) [MOD U] :=
          ((Nat.ModEq.refl a).mul (Nat.mod_modEq _ _).symm).mul (Nat.mod_modEq _ _).symm
        rw [show a * x * y * w * u = a * (x * y) * (w * u) by ring]
        exact e
      have hE := expAlg U a (x * y) (w * u) ((x * y) % U) ((x * y) / U) ((w * u) % U) ((w * u) / U)
        ((a * ((x * y) % U)) % U) ((a * ((x * y) % U)) / U) ((a * ((w * u) % U)) % U)
        ((a * ((w * u) % U)) / U) hU0 (Nat.mod_add_div _ _).symm (Nat.mod_add_div _ _).symm
        (Nat.mod_add_div _ _).symm (Nat.mod_add_div _ _).symm
      rw [hmod, show a * x * y * w * u = a * (x * y) * (w * u) by ring, hE]
      split_ifs
      · ring
      · rfl
    · intro b _ hb
      have : (w * u) % U ≠ b := fun h => hb h.symm
      simp [this]
    · intro h; exact absurd (hmem w u hw hu) h
  · intro b _ hb
    apply sum_eq_zero
    intro γ₂ _
    have : (x * y) % U ≠ b := fun h => hb h.symm
    simp [this]
  · intro h; exact absurd (hmem x y hx hy) h


lemma csA (s S : Finset ℕ) (hS : S ⊆ s) (F G : ℕ → ℕ → ℝ) (R : ℝ)
    (hF : ∀ i ∈ s, ∑ j ∈ s, F i j ^ 2 ≤ R) (hG : ∀ j ∈ s, ∑ i ∈ s, G i j ^ 2 ≤ R) :
    (∑ i ∈ s, ∑ j ∈ s, if j ∈ S then F i j * G i j else 0) ^ 2 ≤
      ((s.card : ℝ) * R) * ((S.card : ℝ) * R) := by
  have e1 : (∑ i ∈ s, ∑ j ∈ s, if j ∈ S then F i j * G i j else 0) =
      ∑ z ∈ s ×ˢ s, (if z.2 ∈ S then F z.1 z.2 else 0) * (if z.2 ∈ S then G z.1 z.2 else 0) := by
    rw [Finset.sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [e1]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have hA : ∑ z ∈ s ×ˢ s, (if z.2 ∈ S then F z.1 z.2 else 0) ^ 2 ≤ (s.card : ℝ) * R := by
    rw [Finset.sum_product]
    calc ∑ i ∈ s, ∑ j ∈ s, (if (i, j).2 ∈ S then F (i, j).1 (i, j).2 else 0) ^ 2
        ≤ ∑ i ∈ s, ∑ j ∈ s, F i j ^ 2 := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          split_ifs <;> simp [sq_nonneg]
      _ ≤ ∑ i ∈ s, R := sum_le_sum hF
      _ = (s.card : ℝ) * R := by rw [sum_const, nsmul_eq_mul]
  have hB : ∑ z ∈ s ×ˢ s, (if z.2 ∈ S then G z.1 z.2 else 0) ^ 2 ≤ (S.card : ℝ) * R := by
    rw [Finset.sum_product, Finset.sum_comm]
    calc ∑ j ∈ s, ∑ i ∈ s, (if (i, j).2 ∈ S then G (i, j).1 (i, j).2 else 0) ^ 2
        = ∑ j ∈ s, if j ∈ S then ∑ i ∈ s, G i j ^ 2 else 0 := by
          refine sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ j ∈ s, if j ∈ S then R else 0 := by
          refine sum_le_sum fun j hj => ?_
          split_ifs
          · exact hG j hj
          · exact le_rfl
      _ = (S.card : ℝ) * R := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS, sum_const,
            nsmul_eq_mul]
  exact mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans hA)

lemma part3 (s Ξ : Finset ℕ) (U a : ℕ) (E : ℕ → ℂ) (hE : ∀ m, ‖E m‖ = 1) (M₁ M₂ : ℕ → ℕ → ℂ)
    (R : ℝ) (hR : 0 ≤ R)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, (a * x) % U = (a * y) % U → x = y)
    (h1 : ∀ γ ∈ s, ∑ γ' ∈ s, ‖M₁ γ ((a * γ') % U)‖ ^ 2 ≤ R)
    (h2 : ∀ γ ∈ s, ∑ γ' ∈ s, ‖M₂ γ ((a * γ') % U)‖ ^ 2 ≤ R) :
    ∑ c ∈ s, ‖(∑ γ₁ ∈ s, ∑ γ₂ ∈ s, if (a * γ₁ * γ₂) % U = c then
        E (a * γ₁ * γ₂) * M₁ γ₁ ((a * γ₂) % U) * M₂ γ₂ ((a * γ₁) % U) else 0) -
      (∑ γ₁ ∈ s, ∑ γ₂ ∈ s, if (a * γ₁ * γ₂) % U = c ∧ (a * γ₂) % U ∉ Ξ ∧ (a * γ₁) % U ∉ Ξ then
        E (a * γ₁ * γ₂) * M₁ γ₁ ((a * γ₂) % U) * M₂ γ₂ ((a * γ₁) % U) else 0)‖ ≤
      2 * Real.sqrt (((s.card : ℝ) * R) * ((Ξ.card : ℝ) * R)) := by
  set F : ℕ → ℕ → ℝ := fun γ₁ γ₂ => ‖M₁ γ₁ ((a * γ₂) % U)‖ with hFd
  set G : ℕ → ℕ → ℝ := fun γ₁ γ₂ => ‖M₂ γ₂ ((a * γ₁) % U)‖ with hGd
  set S := s.filter (fun γ => (a * γ) % U ∈ Ξ) with hSd
  have hFG : ∀ γ₁ γ₂, 0 ≤ F γ₁ γ₂ * G γ₁ γ₂ := fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have step1 : ∀ c ∈ s, ‖(∑ γ₁ ∈ s, ∑ γ₂ ∈ s, if (a * γ₁ * γ₂) % U = c then
        E (a * γ₁ * γ₂) * M₁ γ₁ ((a * γ₂) % U) * M₂ γ₂ ((a * γ₁) % U) else 0) -
      (∑ γ₁ ∈ s, ∑ γ₂ ∈ s, if (a * γ₁ * γ₂) % U = c ∧ (a * γ₂) % U ∉ Ξ ∧ (a * γ₁) % U ∉ Ξ then
        E (a * γ₁ * γ₂) * M₁ γ₁ ((a * γ₂) % U) * M₂ γ₂ ((a * γ₁) % U) else 0)‖ ≤
      ∑ γ₁ ∈ s, ∑ γ₂ ∈ s, if (a * γ₁ * γ₂) % U = c then
        ((if γ₂ ∈ S then F γ₁ γ₂ * G γ₁ γ₂ else 0) + (if γ₁ ∈ S then F γ₁ γ₂ * G γ₁ γ₂ else 0))
        else 0 := by
    intro c _
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun γ₁ hγ₁ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun γ₂ hγ₂ => ?_)
    have hV : ‖E (a * γ₁ * γ₂) * M₁ γ₁ ((a * γ₂) % U) * M₂ γ₂ ((a * γ₁) % U)‖ =
        F γ₁ γ₂ * G γ₁ γ₂ := by
      rw [norm_mul, norm_mul, hE, one_mul]
    have hS1 : γ₁ ∈ S ↔ (a * γ₁) % U ∈ Ξ := by simp [hSd, hγ₁]
    have hS2 : γ₂ ∈ S ↔ (a * γ₂) % U ∈ Ξ := by simp [hSd, hγ₂]
    have h0 := hFG γ₁ γ₂
    by_cases hP : (a * γ₁ * γ₂) % U = c
    · by_cases hA : (a * γ₂) % U ∈ Ξ
      · have hA' : γ₂ ∈ S := hS2.2 hA
        simp only [hP, hA, hA', true_and, not_true_eq_false, false_and, ite_true, ite_false, sub_zero, hV]
        split_ifs <;> linarith
      · by_cases hB : (a * γ₁) % U ∈ Ξ
        · have hB' : γ₁ ∈ S := hS1.2 hB
          simp only [hP, hA, hB, hB', true_and, not_true_eq_false, not_false_eq_true, and_false,
            ite_true, ite_false, sub_zero, hV]
          split_ifs <;> linarith
        · simp only [hP, hA, hB, true_and, not_false_eq_true, and_self, ite_true, sub_self, norm_zero]
          split_ifs <;> linarith
    · simp [hP]
  have step2 : ∑ c ∈ s, ∑ γ₁ ∈ s, ∑ γ₂ ∈ s, (if (a * γ₁ * γ₂) % U = c then
        ((if γ₂ ∈ S then F γ₁ γ₂ * G γ₁ γ₂ else 0) + (if γ₁ ∈ S then F γ₁ γ₂ * G γ₁ γ₂ else 0))
        else 0) ≤
      ∑ γ₁ ∈ s, ∑ γ₂ ∈ s, ((if γ₂ ∈ S then F γ₁ γ₂ * G γ₁ γ₂ else 0) +
        (if γ₁ ∈ S then F γ₁ γ₂ * G γ₁ γ₂ else 0)) := by
    refine Finset.sum_comm.trans_le (sum_le_sum fun γ₁ _ =>
      Finset.sum_comm.trans_le (sum_le_sum fun γ₂ _ => ?_))
    rw [Finset.sum_ite_eq]
    have : 0 ≤ (if γ₂ ∈ S then F γ₁ γ₂ * G γ₁ γ₂ else 0) + (if γ₁ ∈ S then F γ₁ γ₂ * G γ₁ γ₂ else 0) := by
      have := hFG γ₁ γ₂
      split_ifs <;> linarith
    by_cases hm : (a * γ₁ * γ₂) % U ∈ s
    · simp only [hm, ite_true, le_refl]
    · simp only [hm, ite_false]; exact this
  have hSs : S ⊆ s := filter_subset _ _
  have hSc : (S.card : ℝ) ≤ Ξ.card := by
    have : S.card ≤ Ξ.card := by
      refine Finset.card_le_card_of_injOn (fun γ => (a * γ) % U) ?_ ?_
      · intro γ hγ
        exact (mem_filter.1 hγ).2
      · intro x hx y hy h
        exact hinj x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 h
    exact_mod_cast this
  have hFrow : ∀ i ∈ s, ∑ j ∈ s, F i j ^ 2 ≤ R := fun i hi => h1 i hi
  have hGcol : ∀ j ∈ s, ∑ i ∈ s, G i j ^ 2 ≤ R := fun j hj => h2 j hj
  have hXA := csA s S hSs F G R hFrow hGcol
  have hXB : (∑ i ∈ s, ∑ j ∈ s, if i ∈ S then F i j * G i j else 0) ^ 2 ≤
      ((s.card : ℝ) * R) * ((S.card : ℝ) * R) := by
    have := csA s S hSs (fun j i => G i j) (fun j i => F i j) R hGcol hFrow
    rw [Finset.sum_comm]
    simpa only [mul_comm] using this
  have hsR : 0 ≤ (s.card : ℝ) * R := mul_nonneg (Nat.cast_nonneg _) hR
  have hmono : Real.sqrt (((s.card : ℝ) * R) * ((S.card : ℝ) * R)) ≤
      Real.sqrt (((s.card : ℝ) * R) * ((Ξ.card : ℝ) * R)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSc hR) hsR)
  have hA' := (le_abs_self _).trans (Real.abs_le_sqrt hXA)
  have hB' := (le_abs_self _).trans (Real.abs_le_sqrt hXB)
  calc _ ≤ ∑ c ∈ s, ∑ γ₁ ∈ s, ∑ γ₂ ∈ s, (if (a * γ₁ * γ₂) % U = c then
        ((if γ₂ ∈ S then F γ₁ γ₂ * G γ₁ γ₂ else 0) + (if γ₁ ∈ S then F γ₁ γ₂ * G γ₁ γ₂ else 0))
        else 0) := sum_le_sum step1
    _ ≤ _ := step2
    _ = (∑ i ∈ s, ∑ j ∈ s, if j ∈ S then F i j * G i j else 0) +
        (∑ i ∈ s, ∑ j ∈ s, if i ∈ S then F i j * G i j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
    _ ≤ _ := by linarith

end CarryFFD

theorem Conjectures.Goldbach.PostgrhCarryFourierFiberDecoupling : (∀ (p r a : ℕ), Nat.Prime p → 1 ≤ r → Nat.Coprime a p → let U : ℕ := p ^ r; let q : ℕ := p ^ (2 * r); let Ir : Finset ℕ := (Finset.Ico 1 U).filter (fun x => Nat.Coprime x p); let e_q : ℕ → ℂ := fun m => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (q : ℂ))); let carryMat : (ℕ → ℂ) → (ℕ → ℂ) → ℕ → ℕ → ℂ := fun A B γ ξ => Finset.sum Ir (fun x => Finset.sum Ir (fun y => if (x * y) % U = γ then A x * B y * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((ξ * ((x * y) / U) : ℕ) : ℂ) / (U : ℂ))) else 0)); let D_max : ℝ := (((Finset.Ico 1 q).sup (fun b => (Nat.divisors b).card) : ℕ) : ℝ); ∀ (α₁ α₂ α₃ α₄ : ℕ → ℂ), (∀ c ∈ Ir, Finset.sum Ir (fun x => Finset.sum Ir (fun y => Finset.sum Ir (fun w => Finset.sum Ir (fun u => if (a * x * y * w * u) % U = c then α₁ x * α₂ y * α₃ w * α₄ u * e_q (a * x * y * w * u) else 0)))) = Finset.sum Ir (fun γ₁ => Finset.sum Ir (fun γ₂ => if (a * γ₁ * γ₂) % U = c then e_q (a * γ₁ * γ₂) * carryMat α₁ α₂ γ₁ ((a * γ₂) % U) * carryMat α₃ α₄ γ₂ ((a * γ₁) % U) else 0))) ∧ ((∀ x ∈ Ir, ‖α₁ x‖ ≤ 1 ∧ ‖α₂ x‖ ≤ 1) → ∀ γ ∈ Ir, Finset.sum (Finset.range U) (fun ξ => ‖carryMat α₁ α₂ γ ξ‖ ^ 2) ≤ (U : ℝ) * (Nat.totient U : ℝ) * D_max) ∧ ((∀ x ∈ Ir, ‖α₁ x‖ ≤ 1 ∧ ‖α₂ x‖ ≤ 1 ∧ ‖α₃ x‖ ≤ 1 ∧ ‖α₄ x‖ ≤ 1) → ∀ (Ξ_maj : Finset ℕ), Ξ_maj ⊆ Ir → Finset.sum Ir (fun c => ‖(Finset.sum Ir (fun γ₁ => Finset.sum Ir (fun γ₂ => if (a * γ₁ * γ₂) % U = c then e_q (a * γ₁ * γ₂) * carryMat α₁ α₂ γ₁ ((a * γ₂) % U) * carryMat α₃ α₄ γ₂ ((a * γ₁) % U) else 0))) - (Finset.sum Ir (fun γ₁ => Finset.sum Ir (fun γ₂ => if (a * γ₁ * γ₂) % U = c ∧ (a * γ₂) % U ∉ Ξ_maj ∧ (a * γ₁) % U ∉ Ξ_maj then e_q (a * γ₁ * γ₂) * carryMat α₁ α₂ γ₁ ((a * γ₂) % U) * carryMat α₃ α₄ γ₂ ((a * γ₁) % U) else 0)))‖) ≤ 2 * Real.sqrt (Ξ_maj.card : ℝ) * ((q : ℝ) ^ ((5 : ℝ) / 4)) * D_max)) := by
  intro p r a hp hr ha U q Ir e_q carryMat D_max α₁ α₂ α₃ α₄
  have hU0 : 0 < p ^ r := pow_pos hp.pos r
  refine ⟨?_, ?_, ?_⟩
  · intro c _
    exact CarryFFD.part1 p r a hp hr α₁ α₂ α₃ α₄ c
  · intro hα γ hγ
    exact CarryFFD.rowBound p r hp hr α₁ α₂ hα γ hγ
  · intro hα Ξ _
    have hR0 : 0 ≤ (U : ℝ) * (Nat.totient U : ℝ) * D_max := by
      have : 0 ≤ D_max := CarryFFD.Dm_nonneg q
      positivity
    have hinj : ∀ x ∈ Ir, ∀ y ∈ Ir, (a * x) % U = (a * y) % U → x = y := by
      intro x hx y hy h
      exact CarryFFD.injmod p r a x y ha (CarryFFD.memIrs p r x hx).2.1
        (CarryFFD.memIrs p r y hy).2.1 h
    have h1 : ∀ γ ∈ Ir, ∑ γ' ∈ Ir, ‖carryMat α₁ α₂ γ ((a * γ') % U)‖ ^ 2 ≤
        (U : ℝ) * (Nat.totient U : ℝ) * D_max := fun γ hγ =>
      (CarryFFD.reindex Ir U a hU0 hinj (fun ξ => ‖carryMat α₁ α₂ γ ξ‖ ^ 2)
        (fun _ => sq_nonneg _)).trans
        (CarryFFD.rowBound p r hp hr α₁ α₂ (fun x hx => ⟨(hα x hx).1, (hα x hx).2.1⟩) γ hγ)
    have h2 : ∀ γ ∈ Ir, ∑ γ' ∈ Ir, ‖carryMat α₃ α₄ γ ((a * γ') % U)‖ ^ 2 ≤
        (U : ℝ) * (Nat.totient U : ℝ) * D_max := fun γ hγ =>
      (CarryFFD.reindex Ir U a hU0 hinj (fun ξ => ‖carryMat α₃ α₄ γ ξ‖ ^ 2)
        (fun _ => sq_nonneg _)).trans
        (CarryFFD.rowBound p r hp hr α₃ α₄ (fun x hx => ⟨(hα x hx).2.2.1, (hα x hx).2.2.2⟩) γ hγ)
    have hmain := CarryFFD.part3 Ir Ξ U a e_q (CarryFFD.norm_eQ q) (carryMat α₁ α₂) (carryMat α₃ α₄)
      _ hR0 hinj h1 h2
    refine hmain.trans ?_
    have hD : 0 ≤ D_max := CarryFFD.Dm_nonneg q
    have hcard : ((Ir.card : ℕ) : ℝ) ≤ (Nat.totient U : ℝ) := by exact_mod_cast CarryFFD.cardIr p r
    have hphi : (Nat.totient U : ℝ) ≤ (U : ℝ) := by exact_mod_cast Nat.totient_le U
    have hq' : (q : ℝ) = (U : ℝ) ^ 2 := by
      have : q = U ^ 2 := by
        show p ^ (2 * r) = (p ^ r) ^ 2
        rw [← pow_mul, mul_comm]
      rw [this]; push_cast; ring
    have ht : ((q : ℝ) ^ ((5 : ℝ) / 4)) ^ 2 = (U : ℝ) ^ 5 := by
      rw [hq', ← Real.rpow_natCast ((U : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
      norm_num
    have htn : 0 ≤ (q : ℝ) ^ ((5 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hm0 : 0 ≤ (Ξ.card : ℝ) := Nat.cast_nonneg _
    have hU0' : 0 ≤ (U : ℝ) := Nat.cast_nonneg _
    have hphi0 : 0 ≤ (Nat.totient U : ℝ) := Nat.cast_nonneg _
    have hc0 : 0 ≤ ((Ir.card : ℕ) : ℝ) := Nat.cast_nonneg _
    have key : Real.sqrt ((((Ir.card : ℕ) : ℝ) * ((U : ℝ) * (Nat.totient U : ℝ) * D_max)) *
        ((Ξ.card : ℝ) * ((U : ℝ) * (Nat.totient U : ℝ) * D_max))) ≤
        Real.sqrt (Ξ.card : ℝ) * ((q : ℝ) ^ ((5 : ℝ) / 4)) * D_max := by
      have hy : 0 ≤ Real.sqrt (Ξ.card : ℝ) * ((q : ℝ) ^ ((5 : ℝ) / 4)) * D_max :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) htn) hD
      have h3 : ((Ir.card : ℕ) : ℝ) * (Nat.totient U : ℝ) ^ 2 ≤ (U : ℝ) ^ 3 := by
        calc ((Ir.card : ℕ) : ℝ) * (Nat.totient U : ℝ) ^ 2 ≤ (U : ℝ) * (U : ℝ) ^ 2 :=
              mul_le_mul (hcard.trans hphi) (pow_le_pow_left₀ hphi0 hphi 2) (by positivity) hU0'
          _ = (U : ℝ) ^ 3 := by ring
      have hxy : (((Ir.card : ℕ) : ℝ) * ((U : ℝ) * (Nat.totient U : ℝ) * D_max)) *
          ((Ξ.card : ℝ) * ((U : ℝ) * (Nat.totient U : ℝ) * D_max)) ≤
          (Real.sqrt (Ξ.card : ℝ) * ((q : ℝ) ^ ((5 : ℝ) / 4)) * D_max) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hm0, ht]
        calc (((Ir.card : ℕ) : ℝ) * ((U : ℝ) * (Nat.totient U : ℝ) * D_max)) *
              ((Ξ.card : ℝ) * ((U : ℝ) * (Nat.totient U : ℝ) * D_max))
            = (((Ir.card : ℕ) : ℝ) * (Nat.totient U : ℝ) ^ 2) * ((Ξ.card : ℝ) * (U : ℝ) ^ 2 * D_max ^ 2) := by
              ring
          _ ≤ (U : ℝ) ^ 3 * ((Ξ.card : ℝ) * (U : ℝ) ^ 2 * D_max ^ 2) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = (Ξ.card : ℝ) * (U : ℝ) ^ 5 * D_max ^ 2 := by ring
      calc _ ≤ Real.sqrt ((Real.sqrt (Ξ.card : ℝ) * ((q : ℝ) ^ ((5 : ℝ) / 4)) * D_max) ^ 2) :=
            Real.sqrt_le_sqrt hxy
        _ = _ := Real.sqrt_sq hy
    linarith
