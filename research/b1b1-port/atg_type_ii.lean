import Mathlib

/-!
# ATG Type-II interface: the exact Frobenius encoding

For a prime `p > N/2` and positive `m n` with `2 * m * n < N`, the
incidence relation `p = N - m * n` is equivalent to the local Frobenius
identity `z ^ N = z ^ (m * n + 1)` on `ZMod p`.  This file records the
exact algebraic identity and the associated Frobenius-test polynomial
factorization used by the direct Arithmetic Tensor Geometry (ATG) route
to the Goldbach Type-II contribution.
-/

namespace B1B1Port.ATGTypeII

/--
For a prime `p > N/2` and positive `m, n` with `2*m*n < N`, the local Frobenius
identity `z^N = z^(m*n+1)` for every `z : ZMod p` holds exactly when `p = N - m*n`.
-/
theorem frobenius_typeII_iff
    {N p m n : ℕ} (hp : p.Prime) (hpgt : N < 2 * p)
    (hmn1 : 1 ≤ m * n) (hmnlt : 2 * (m * n) < N) :
    (∀ z : ZMod p, z ^ N = z ^ (m * n + 1)) ↔ p = N - m * n := by
  have : Fact p.Prime := ⟨hp⟩
  have hmn_le : m * n ≤ N := by omega
  constructor
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have horder : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units]
    have hcast : ((g : (ZMod p)ˣ) : ZMod p) ^ N =
        ((g : (ZMod p)ˣ) : ZMod p) ^ (m * n + 1) := h (g : ZMod p)
    have hsub : m * n + 1 ≤ N := by omega
    have hpow : (((g : (ZMod p)ˣ) : ZMod p)) ^ (N - (m * n + 1)) = 1 := by
      have hcancel : ((g : (ZMod p)ˣ) : ZMod p) ^ (m * n + 1) *
          ((g : (ZMod p)ˣ) : ZMod p) ^ (N - (m * n + 1)) =
          ((g : (ZMod p)ˣ) : ZMod p) ^ N := by
        rw [← pow_add, Nat.add_sub_cancel' hsub]
      have hg0 : ((g : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero g
      exact mul_left_cancel₀ (pow_ne_zero _ hg0) (by rw [hcancel, ← hcast, mul_one])
    have horder_cast : orderOf ((g : (ZMod p)ˣ) : ZMod p) = p - 1 := by
      rw [← horder]
      exact orderOf_injective (Units.coeHom (ZMod p)) Units.val_injective g
    have hdvd : p - 1 ∣ N - (m * n + 1) := by
      rw [← horder_cast]
      exact orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < N - (m * n + 1) := by omega
    have hlt : N - (m * n + 1) < 2 * (p - 1) := by
      have hp2 : 2 ≤ p := hp.two_le
      omega
    obtain ⟨k, hk⟩ := hdvd
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst this
      simp at hk
      omega
    have hklt : k < 2 := by
      rw [hk] at hlt
      have hp1pos : 0 < p - 1 := by have := hp.two_le; omega
      have hk2 : k * (p - 1) < 2 * (p - 1) := by
        rw [mul_comm k (p - 1)]
        exact hlt
      exact (Nat.mul_lt_mul_right hp1pos).mp hk2
    have hk1 : k = 1 := by omega
    rw [hk1] at hk
    simp at hk
    omega
  · intro heq z
    have hpge : m * n ≤ p := by omega
    have hN : N = p + m * n := by omega
    rw [hN, pow_add, ZMod.pow_card, pow_succ]
    ring

/--
If `p = N - m*n`, then over `ZMod p` the Frobenius test polynomial factors as
`X^(m*n+1) - X^N = X^(m*n) * (X - X^p)`.
-/
theorem goldbach_polynomial_factor
    {N p m n : ℕ} (heq : p = N - m * n) (hmn : m * n ≤ N) :
    (Polynomial.X ^ (m * n + 1) - Polynomial.X ^ N : Polynomial (ZMod p)) =
      Polynomial.X ^ (m * n) * (Polynomial.X - Polynomial.X ^ p) := by
  have hN : N = p + m * n := by omega
  rw [hN]
  calc
    (Polynomial.X ^ (m * n + 1) - Polynomial.X ^ (p + m * n) : Polynomial (ZMod p))
        = Polynomial.X ^ (m * n + 1) - Polynomial.X ^ (m * n + p) := by
          rw [Nat.add_comm p (m * n)]
    _ = Polynomial.X ^ (m * n) * Polynomial.X - Polynomial.X ^ (m * n) * Polynomial.X ^ p := by
          rw [pow_succ, ← pow_add]
    _ = Polynomial.X ^ (m * n) * (Polynomial.X - Polynomial.X ^ p) := by ring

/--
The Frobenius test polynomial vanishes on all of `ZMod p` exactly when `p = N - m*n`,
in the range of the Goldbach Type-II encoding.
-/
theorem goldbach_polynomial_vanishes_iff
    {N p m n : ℕ} (hp : p.Prime) (hpgt : N < 2 * p)
    (hmn1 : 1 ≤ m * n) (hmnlt : 2 * (m * n) < N) :
    (∀ z : ZMod p,
      (Polynomial.X ^ (m * n + 1) - Polynomial.X ^ N : Polynomial (ZMod p)).eval z = 0) ↔
      p = N - m * n := by
  have h := frobenius_typeII_iff (N := N) (p := p) (m := m) (n := n) hp hpgt hmn1 hmnlt
  rw [← h]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  constructor
  · intro hz z
    have := hz z
    exact (sub_eq_zero.mp this).symm
  · intro hz z
    exact sub_eq_zero.mpr (hz z).symm

/--
The pure `z`-leg `E_{N,p}(m,n,z) = z^(m*n+1)` of the Frobenius test tensor.
The exponent couples `m` and `n`, so this component is not a pure tensor on the
separated three-leg layout.
-/
def frobeniusComponent (p : ℕ) (m n : ℕ) (z : ZMod p) : ZMod p :=
  z ^ (m * n + 1)

/--
The pure constant-exponent leg `J_{N,p}(m,n,z) = z^N` of the Frobenius test tensor.
It ignores `m` and `n` and is pure on the separated layout.
-/
def targetComponent (N p : ℕ) (_m _n : ℕ) (z : ZMod p) : ZMod p :=
  z ^ N

/--
The three-index Frobenius incidence tensor on the separated layout `(m,n,z)`:
`T_{N,p}(m,n,z) = z^(m*n+1) - z^N` in `ZMod p`.
-/
def incidenceTensor (N p : ℕ) (m n : ℕ) (z : ZMod p) : ZMod p :=
  frobeniusComponent p m n z - targetComponent N p m n z

@[simp] theorem incidenceTensor_apply (N p m n : ℕ) (z : ZMod p) :
    incidenceTensor N p m n z = z ^ (m * n + 1) - z ^ N := rfl

/-- A tensor on the separated three-site layout `(m,n,z)` is pure if its three
coordinates factor independently. -/
def IsSeparatedPure {p : ℕ} (F : ℕ → ℕ → ZMod p → ZMod p) : Prop :=
  ∃ u : ℕ → ZMod p, ∃ v : ℕ → ZMod p, ∃ w : ZMod p → ZMod p,
    ∀ m n z, F m n z = u m * v n * w z

theorem targetComponent_isSeparatedPure (N p : ℕ) :
    IsSeparatedPure (fun (m n : ℕ) (z : ZMod p) => targetComponent N p m n z) := by
  refine ⟨fun _ => 1, fun _ => 1, fun z => z ^ N, ?_⟩
  intro m n z
  simp [targetComponent]

/-- The slice of the incidence tensor at `(m,n)` vanishes on every `z : ZMod p`
exactly when `(m,n)` is in the Goldbach incidence `p = N - m*n`. -/
theorem incidenceTensor_slice_eq_zero_iff
    {N p m n : ℕ} (hp : p.Prime) (hpgt : N < 2 * p)
    (hmn1 : 1 ≤ m * n) (hmnlt : 2 * (m * n) < N) :
    (∀ z : ZMod p, incidenceTensor N p m n z = 0) ↔ p = N - m * n := by
  constructor
  · intro h
    exact (frobenius_typeII_iff (N := N) (p := p) (m := m) (n := n)
      hp hpgt hmn1 hmnlt).mp (fun z => (sub_eq_zero.mp (h z)).symm)
  · intro heq z
    exact sub_eq_zero.mpr ((frobenius_typeII_iff (N := N) (p := p) (m := m) (n := n)
      hp hpgt hmn1 hmnlt).mpr heq z).symm

/-- Equivalently, the slice at `(m,n)` is not identically zero exactly when
`p ≠ N - m*n`. -/
theorem incidenceTensor_slice_nonzero_iff
    {N p m n : ℕ} (hp : p.Prime) (hpgt : N < 2 * p)
    (hmn1 : 1 ≤ m * n) (hmnlt : 2 * (m * n) < N) :
    (∃ z : ZMod p, incidenceTensor N p m n z ≠ 0) ↔ p ≠ N - m * n := by
  constructor
  · rintro ⟨z, hz⟩ heq
    exact hz ((incidenceTensor_slice_eq_zero_iff (N := N) (p := p) (m := m) (n := n)
      hp hpgt hmn1 hmnlt).mpr heq z)
  · intro hne
    by_contra h
    have hall : ∀ z : ZMod p, incidenceTensor N p m n z = 0 := by
      intro z
      by_contra hz
      exact h ⟨z, hz⟩
    exact hne ((incidenceTensor_slice_eq_zero_iff (N := N) (p := p) (m := m) (n := n)
      hp hpgt hmn1 hmnlt).mp hall)

/-- The quotient root tensor entry
`Q_{N,p}(m,n,k) = (g^k)^(N-1-m*n)` in `ZMod p`, where `g` is a primitive
root of `F_p^×` and `k` enumerates the `p-1` roots of unity. -/
def rootQuotientTensor (N p : ℕ) (g : (ZMod p)ˣ) (m n k : ℕ) : ZMod p :=
  (((g ^ k : (ZMod p)ˣ) : ZMod p)) ^ (N - 1 - m * n)

/-- Contraction of the quotient root tensor over all `p-1` roots of unity,
`D_{N,p}(m,n) = (p-1)^(-1) Σ_k Q_{N,p}(m,n,k)`. -/
def rootAveragedDetector (N p : ℕ) (g : (ZMod p)ˣ) (m n : ℕ) : ZMod p :=
  ((p - 1 : ℕ) : ZMod p)⁻¹ *
    ∑ k ∈ Finset.range (p - 1), rootQuotientTensor N p g m n k

/-- Geometric-sum orthogonality for the `(p-1)`-st roots of unity in `ZMod p`. -/
theorem root_sum_pow_eq (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) (e : ℕ) :
    (∑ k ∈ Finset.range (p - 1),
      (((g ^ k : (ZMod p)ˣ) : ZMod p) ^ e)) =
      if (p - 1 ∣ e) then ((p - 1 : ℕ) : ZMod p) else 0 := by
  let w : ZMod p := ((g ^ e : (ZMod p)ˣ) : ZMod p)
  have hsum : (∑ k ∈ Finset.range (p - 1),
      (((g ^ k : (ZMod p)ˣ) : ZMod p) ^ e)) =
      ∑ k ∈ Finset.range (p - 1), w ^ k := by
    apply Finset.sum_congr rfl
    intro k _hk
    dsimp [w]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hgA : g ^ (p - 1) = 1 := by
    rw [← hg]
    exact pow_orderOf_eq_one g
  have hgA' : ((g : (ZMod p)ˣ) : ZMod p) ^ (p - 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val (a := g) (n := p - 1), hgA, Units.val_one]
  have hw_order : w ^ (p - 1) = 1 := by
    dsimp [w]
    rw [← pow_mul, mul_comm e (p - 1), pow_mul, hgA', one_pow]
  have hw_iff : w = 1 ↔ (p - 1) ∣ e := by
    constructor
    · intro hw
      have hge : g ^ e = 1 := by
        apply Units.ext
        simpa [w] using hw
      have hdvd : orderOf g ∣ e :=
        (orderOf_dvd_iff_pow_eq_one (x := g) (n := e)).mpr hge
      rwa [hg] at hdvd
    · intro hd
      have hd' : orderOf g ∣ e := by rwa [hg]
      have hge : g ^ e = 1 :=
        (orderOf_dvd_iff_pow_eq_one (x := g) (n := e)).mp hd'
      dsimp [w]
      simpa using congrArg (fun u : (ZMod p)ˣ => ((u : ZMod p))) hge
  rw [hsum]
  by_cases hd : (p - 1) ∣ e
  · rw [ite_eq_left hd]
    have hw : w = 1 := hw_iff.mpr hd
    simp [hw]
  · rw [ite_eq_right hd]
    have hw : w ≠ 1 := fun h => hd (hw_iff.mp h)
    rw [geom_sum_eq hw (p - 1), hw_order]
    simp

private lemma ZMod_p_sub_one_ne_zero (p : ℕ) [Fact p.Prime] :
    ((p - 1 : ℕ) : ZMod p) ≠ 0 := by
  have hp := Fact.out (p := p.Prime)
  have h1 : 0 < p - 1 := by have := hp.two_le; omega
  have h2 : p - 1 < p := by have := hp.one_lt; omega
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h1 h2

/-- The contracted quotient tensor is the exact fixed-target detector in the
Goldbach Type-II range: it equals `1` when `p = N - m*n` and `0` otherwise. -/
theorem rootAveragedDetector_eq_indicator
    {N p m n : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) (hpgt : N < 2 * p)
    (hmn1 : 1 ≤ m * n) (hmnlt : 2 * (m * n) < N) :
    rootAveragedDetector N p g m n = if p = N - m * n then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < N - 1 - m * n := by omega
  have hlt : N - 1 - m * n < 2 * (p - 1) := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hdiv_iff : (p - 1) ∣ (N - 1 - m * n) ↔ p = N - m * n := by
    constructor
    · intro hd
      obtain ⟨k, hk⟩ := hd
      have hp1pos : 0 < p - 1 := by have := hp.two_le; omega
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := Nat.eq_zero_of_not_pos hk0
        subst this
        simp at hk
        omega
      have hklt : k < 2 := by
        rw [hk] at hlt
        have hk2 : k * (p - 1) < 2 * (p - 1) := by
          rw [mul_comm k (p - 1)]
          exact hlt
        exact (Nat.mul_lt_mul_right hp1pos).mp hk2
      have hk1 : k = 1 := by omega
      rw [hk1] at hk
      simp at hk
      omega
    · intro heq
      have hexp : N - 1 - m * n = p - 1 := by omega
      rw [hexp]
  unfold rootAveragedDetector rootQuotientTensor
  rw [root_sum_pow_eq p g hg]
  have hp1_ne : ((p - 1 : ℕ) : ZMod p) ≠ 0 := ZMod_p_sub_one_ne_zero p
  by_cases heq : p = N - m * n
  · rw [ite_eq_left (hdiv_iff.mpr heq), ite_eq_left heq]
    exact inv_mul_cancel₀ hp1_ne
  · rw [ite_eq_right (mt hdiv_iff.mp heq), ite_eq_right heq]
    simp

end B1B1Port.ATGTypeII

#print axioms B1B1Port.ATGTypeII.frobenius_typeII_iff
#print axioms B1B1Port.ATGTypeII.goldbach_polynomial_factor
#print axioms B1B1Port.ATGTypeII.goldbach_polynomial_vanishes_iff
#print axioms B1B1Port.ATGTypeII.incidenceTensor_slice_eq_zero_iff
#print axioms B1B1Port.ATGTypeII.incidenceTensor_slice_nonzero_iff
#print axioms B1B1Port.ATGTypeII.targetComponent_isSeparatedPure
#print axioms B1B1Port.ATGTypeII.root_sum_pow_eq
#print axioms B1B1Port.ATGTypeII.rootAveragedDetector_eq_indicator
