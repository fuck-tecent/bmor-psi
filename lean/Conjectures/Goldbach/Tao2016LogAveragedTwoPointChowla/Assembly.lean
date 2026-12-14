import Mathlib
import Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla.PrimeSupply
import Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla.Entropy
import Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla.LogMeasure
import Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla.FourierAverage

/-!
# Tao (2016) Entropy Decrement Assembly

Combines `PrimeSupply`, `Entropy`, `LogMeasure`, and `FourierAverage` via Terence Tao's
multi-scale entropy decrement recursion (`P_{m+1} = K_m * P_m`, `L_m = 4 * P_m * h`,
harmonic divergence `∑ 1 / ((m + 2) * log (m + 2)) = ∞`) to prove logarithmically averaged
two-point Chowla along any arithmetic progression:

`∑_{1 ≤ n ≤ N, n ≡ c (mod q)} λ(n) λ(n + h) / n = o(logH N)`.
-/

namespace Tao2016Chowla

open Mr2016 Tao2016

noncomputable section

/-- Boolean parity of `Ω(m)` for positive `m`. -/
def lamBool (m : ℕ) : Bool :=
  decide ((Nat.primeFactorsList m).length % 2 = 0)

/-- Sign `±1` associated with a boolean. -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp [boolSign]

lemma lamR_eq_neg_one_pow {m : ℕ} (hm : m ≠ 0) :
    lamR m = (-1 : ℝ) ^ (Nat.primeFactorsList m).length := by
  unfold lamR
  rw [ArithmeticFunction.liouville_apply hm]
  simp [ArithmeticFunction.cardFactors_apply]

lemma boolSign_lamBool {m : ℕ} (hm : 1 ≤ m) : boolSign (lamBool m) = lamR m := by
  rw [lamR_eq_neg_one_pow (by omega)]
  unfold boolSign lamBool
  by_cases h : (Nat.primeFactorsList m).length % 2 = 0
  · simp only [h, decide_true, ↓reduceIte]
    have heven : Even (Nat.primeFactorsList m).length := Nat.even_iff.mpr h
    exact (Even.neg_one_pow heven).symm
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hodd : Odd (Nat.primeFactorsList m).length := Nat.odd_iff.mpr (by omega)
    exact (Odd.neg_one_pow hodd).symm

lemma lamR_mul (a b : ℕ) : lamR (a * b) = lamR a * lamR b := by
  unfold lamR
  rw [ArithmeticFunction.liouville_apply_mul]
  push_cast
  ring

lemma lamR_prime {p : ℕ} (hp : p.Prime) : lamR p = -1 := by
  rw [lamR_eq_neg_one_pow hp.ne_zero, Nat.primeFactorsList_prime hp]
  norm_num

lemma lamR_prime_mul {p : ℕ} (hp : p.Prime) (k : ℕ) :
    lamR (p * k) = -lamR k := by
  rw [lamR_mul, lamR_prime hp]
  ring

/-- The target AP-restricted two-point correlation function at shift `h`. -/
def apCorr (q c h n : ℕ) : ℝ :=
  (if n % q = c % q then lamR n else 0) * lamR (n + h)

lemma abs_apCorr_le_one (q c h n : ℕ) : |apCorr q c h n| ≤ 1 := by
  unfold apCorr
  rw [abs_mul]
  have h1 : |if n % q = c % q then lamR n else 0| ≤ 1 := by
    split_ifs
    · exact abs_lamR_le_one n
    · norm_num
  have h2 := abs_lamR_le_one (n + h)
  calc
    |if n % q = c % q then lamR n else 0| * |lamR (n + h)| ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

/-- For a prime `p ≡ 1 (mod q)` dividing `n ≥ 1`, `apCorr q c h (n / p) = apCorr q c (p * h) n`. -/
lemma apCorr_div_prime {q c h p n : ℕ} (hp : p.Prime) (hpq : p % q = 1 % q)
    (hdvd : p ∣ n) :
    apCorr q c h (n / p) = apCorr q c (p * h) n := by
  rcases hdvd with ⟨k, rfl⟩
  rw [Nat.mul_div_cancel_left k hp.pos]
  have hmod : (p * k) % q = k % q := by
    rw [Nat.mul_mod, hpq, ← Nat.mul_mod, one_mul]
  have h1 : lamR (p * k) = -lamR k := lamR_prime_mul hp k
  have h2 : lamR (p * k + p * h) = -lamR (k + h) := by
    rw [← Nat.mul_add]
    exact lamR_prime_mul hp (k + h)
  unfold apCorr
  rw [hmod, h1, h2]
  split_ifs <;> ring

/-- Local sign-and-residue block of length `L` starting at `n`. -/
def localBlock (q L : ℕ) (hq : 1 ≤ q) (n : ℕ) : Fin q × (Fin L → Bool) :=
  (⟨n % q, Nat.mod_lt n (by omega)⟩, fun j => lamBool (n + j.1))

lemma rvEnt_localBlock_blocks_eq (q L K : ℕ) (hq : 1 ≤ q) (hL : 1 ≤ L) (hK : 1 ≤ K)
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (_hsum : ∑ n ∈ Ω, w n = 1) :
    rvEnt Ω w (fun n (j : Fin K) => localBlock q L hq (n + j.1 * L)) =
      rvEnt Ω w (localBlock q (K * L) hq) := by
  let enc : (Fin q × (Fin (K * L) → Bool)) → (Fin K → Fin q × (Fin L → Bool)) :=
    fun ⟨r, b⟩ j =>
      (⟨(r.1 + j.1 * L) % q, Nat.mod_lt _ (by omega)⟩,
        fun i => b ⟨j.1 * L + i.1, by
          have hj := j.2; have hi := i.2
          have h1 : (j.1 + 1) * L ≤ K * L := Nat.mul_le_mul_right L (by omega)
          nlinarith⟩)
  let dec : (Fin K → Fin q × (Fin L → Bool)) → (Fin q × (Fin (K * L) → Bool)) :=
    fun f =>
      ((f ⟨0, by omega⟩).1,
        fun t => (f ⟨t.1 / L, Nat.div_lt_of_lt_mul (by linarith [t.2, Nat.mul_comm K L])⟩).2
          ⟨t.1 % L, Nat.mod_lt t.1 (by omega)⟩)
  have h1 : (fun n (j : Fin K) => localBlock q L hq (n + j.1 * L)) =
      enc ∘ localBlock q (K * L) hq := by
    funext n j
    apply Prod.ext
    · apply Fin.ext
      dsimp [enc, localBlock]
      exact (Nat.mod_add_mod n q (j.1 * L)).symm
    · funext i
      dsimp [enc, localBlock]
      rw [add_assoc]
  have h2 : localBlock q (K * L) hq =
      dec ∘ (fun n (j : Fin K) => localBlock q L hq (n + j.1 * L)) := by
    funext n
    apply Prod.ext
    · apply Fin.ext
      dsimp [dec, localBlock]
      simp
    · funext t
      dsimp [dec, localBlock]
      congr 1
      have hdiv : t.1 / L * L + t.1 % L = t.1 := Nat.div_add_mod' t.1 L
      omega
  have hle1 : rvEnt Ω w (fun n (j : Fin K) => localBlock q L hq (n + j.1 * L)) ≤
      rvEnt Ω w (localBlock q (K * L) hq) := by
    rw [h1]
    exact rvEnt_comp_le Ω w hw (localBlock q (K * L) hq) enc
  have hle2 : rvEnt Ω w (localBlock q (K * L) hq) ≤
      rvEnt Ω w (fun n (j : Fin K) => localBlock q L hq (n + j.1 * L)) := by
    rw [h2]
    exact rvEnt_comp_le Ω w hw (fun n (j : Fin K) => localBlock q L hq (n + j.1 * L)) dec
  linarith

lemma rvEnt_localBlock_le (q L : ℕ) (hq : 1 ≤ q)
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1) :
    rvEnt Ω w (localBlock q L hq) ≤ Real.log (q : ℝ) + (L : ℝ) * Real.log 2 := by
  have : Nonempty (Fin q × (Fin L → Bool)) := ⟨(⟨0, by omega⟩, fun _ => false)⟩
  have h1 := rvEnt_le_log_card Ω w hw hsum (localBlock q L hq)
  have hcard : (Fintype.card (Fin q × (Fin L → Bool)) : ℝ) = (q : ℝ) * (2 : ℝ) ^ L := by
    simp [Fintype.card_prod, Fintype.card_pi]
  rw [hcard, Real.log_mul (by exact_mod_cast (by omega : q ≠ 0)) (by positivity),
    Real.log_pow] at h1
  exact h1

/-- Modular residue equivalence `Fin M ≃ ∀ p : ↥P, Fin p` for a finite set of primes `P`. -/
private lemma primesMod_equiv {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∃ e : Fin (∏ p ∈ P, p) ≃ ∀ p : ↥P, Fin p.1,
      ∀ (n : ℕ) (p : ↥P),
        (e ⟨n % (∏ q ∈ P, q), Nat.mod_lt n (Finset.prod_pos fun q hq => (hP q hq).pos)⟩ p).1 =
          n % p.1 := by
  let M := ∏ p ∈ P, p
  have hM : 0 < M := Finset.prod_pos fun p hp => (hP p hp).pos
  let f : Fin M → (∀ p : ↥P, Fin p.1) :=
    fun x p => ⟨x.1 % p.1, Nat.mod_lt x.1 (hP p.1 p.2).pos⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hdiv : ∀ p ∈ P, p ∣ Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) := by
      intro p hp
      have hp_eq : x.1 % p = y.1 % p := congrArg Fin.val (congrFun hxy ⟨p, hp⟩)
      have hmod : (x.1 : ℤ) ≡ (y.1 : ℤ) [ZMOD (p : ℤ)] := by
        rw [Int.ModEq]; exact_mod_cast hp_eq
      exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp hmod.symm)
    have hMdiv : M ∣ Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) :=
      Finset.prod_primes_dvd (Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ))) (fun p hp => (hP p hp).prime) hdiv
    have hlt : Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) < M := by
      have hx := x.2; have hy := y.2; omega
    have h0 : Int.natAbs ((x.1 : ℤ) - (y.1 : ℤ)) = 0 := Nat.eq_zero_of_dvd_of_lt hMdiv hlt
    exact Fin.ext (by omega)
  have hcard : Fintype.card (Fin M) = Fintype.card (∀ p : ↥P, Fin p.1) := by
    simp only [Fintype.card_fin, Fintype.card_pi]
    exact (Finset.prod_attach P (fun p => p)).symm
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  let e : Fin M ≃ (∀ p : ↥P, Fin p.1) := Equiv.ofBijective f hbij
  refine ⟨e, ?_⟩
  intro n p
  change (n % M) % p.1 = n % p.1
  exact Nat.mod_mod_of_dvd n (Finset.dvd_prod_of_mem id p.2)

/-- Mutual information is invariant under applying an equivalence to the first variable. -/
lemma rvMutInfo_eq_of_equiv_left {α α' β : Type*}
    [Fintype α] [Fintype α'] [Fintype β]
    [DecidableEq α] [DecidableEq α'] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (e : α ≃ α') :
    rvMutInfo Ω w (fun n => e (X n)) Y = rvMutInfo Ω w X Y := by
  unfold rvMutInfo rvCondEnt
  have h1 : rvEnt Ω w (fun n => e (X n)) = rvEnt Ω w X :=
    rvEnt_eq_of_equiv Ω w X e
  have h2 : rvEnt Ω w (fun n => (e (X n), Y n)) = rvEnt Ω w (fun n => (X n, Y n)) :=
    rvEnt_eq_of_equiv Ω w (fun n => (X n, Y n)) (e.prodCongr (Equiv.refl β))
  linarith

/-- Mutual information of `(n % p)_{p ∈ P}` with `Y` equals mutual information of `n % (∏ p)` with `Y`. -/
lemma rvMutInfo_primes_mod_eq_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {β : Type*} [Fintype β] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (Y : ℕ → β) :
    rvMutInfo Ω w (fun n (p : ↥P) => (⟨n % p.1, Nat.mod_lt n (hP p.1 p.2).pos⟩ : Fin p.1)) Y =
      rvMutInfo Ω w
        (fun n => (⟨n % (∏ p ∈ P, p),
          Nat.mod_lt n (Finset.prod_pos fun p hp => (hP p hp).pos)⟩ : Fin (∏ p ∈ P, p))) Y := by
  obtain ⟨e, he⟩ := primesMod_equiv hP
  have hcomp :
      (fun n (p : ↥P) => (⟨n % p.1, Nat.mod_lt n (hP p.1 p.2).pos⟩ : Fin p.1)) =
        (fun n => e ⟨n % (∏ p ∈ P, p),
          Nat.mod_lt n (Finset.prod_pos fun p hp => (hP p hp).pos)⟩) := by
    funext n p
    exact Fin.ext (he n p).symm
  rw [hcomp]
  exact rvMutInfo_eq_of_equiv_left Ω w _ Y e

/-- Shift equivariance of `n % M` gives `I(n % M ; Y(n + r)) = I((n + r) % M ; Y(n + r))`. -/
lemma rvMutInfo_mod_shift {M r : ℕ} (hM : 1 ≤ M)
    {β : Type*} [Fintype β] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (Y : ℕ → β) :
    rvMutInfo Ω w (fun n => (⟨n % M, Nat.mod_lt n (by omega)⟩ : Fin M)) (fun n => Y (n + r)) =
      rvMutInfo Ω w (fun n => (⟨(n + r) % M, Nat.mod_lt _ (by omega)⟩ : Fin M))
        (fun n => Y (n + r)) := by
  let σ : Fin M ≃ Fin M :=
    { toFun := fun x => ⟨(x.1 + r) % M, Nat.mod_lt _ (by omega)⟩
      invFun := fun y => ⟨(y.1 + (M - r % M)) % M, Nat.mod_lt _ (by omega)⟩
      left_inv := fun x => by
        apply Fin.ext
        dsimp only
        have hr : r % M < M := Nat.mod_lt r (by omega)
        have hx : x.1 < M := x.2
        have h1 : ((x.1 + r) % M + (M - r % M)) % M = (x.1 + r + (M - r % M)) % M :=
          Nat.mod_add_mod (x.1 + r) M (M - r % M)
        rw [h1]
        have h2 : x.1 + r + (M - r % M) = x.1 + M * (r / M + 1) := by
          have hdiv := Nat.div_add_mod r M
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      right_inv := fun y => by
        apply Fin.ext
        dsimp only
        have hr : r % M < M := Nat.mod_lt r (by omega)
        have hy : y.1 < M := y.2
        have h1 : ((y.1 + (M - r % M)) % M + r) % M = (y.1 + (M - r % M) + r) % M :=
          Nat.mod_add_mod (y.1 + (M - r % M)) M r
        rw [h1]
        have h2 : y.1 + (M - r % M) + r = y.1 + M * (r / M + 1) := by
          have hdiv := Nat.div_add_mod r M
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy] }
  have hcomp :
      (fun n => (⟨(n + r) % M, Nat.mod_lt _ (by omega)⟩ : Fin M)) =
        (fun n => σ ⟨n % M, Nat.mod_lt n (by omega)⟩) := by
    funext n
    apply Fin.ext
    dsimp [σ]
    exact (Nat.mod_add_mod n M r).symm
  rw [hcomp]
  exact (rvMutInfo_eq_of_equiv_left Ω w _ _ σ).symm

/-- Shift continuity of mutual information under the logarithmic measure on `[1, N]`. -/
lemma rvMutInfo_shift_diff {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {N r : ℕ} (hN : 1 ≤ N) (X : ℕ → α) (Y : ℕ → β) :
    |rvMutInfo (Finset.Icc 1 N) (logW N) (fun n => X (n + r)) (fun n => Y (n + r)) -
      rvMutInfo (Finset.Icc 1 N) (logW N) X Y| ≤
      2 * ((Fintype.card α : ℝ) + (Fintype.card β : ℝ) +
          (Fintype.card α : ℝ) * (Fintype.card β : ℝ)) *
        Real.sqrt (3 * (r : ℝ) / logH N) := by
  have hX := rvEnt_shift_diff (r := r) hN X
  have hY := rvEnt_shift_diff (r := r) hN Y
  have hXY := rvEnt_shift_diff (r := r) hN (fun n => (X n, Y n))
  rw [Fintype.card_prod, Nat.cast_mul] at hXY
  have hrew :
      rvMutInfo (Finset.Icc 1 N) (logW N) (fun n => X (n + r)) (fun n => Y (n + r)) -
        rvMutInfo (Finset.Icc 1 N) (logW N) X Y =
      (rvEnt (Finset.Icc 1 N) (logW N) (fun n => X (n + r)) - rvEnt (Finset.Icc 1 N) (logW N) X) +
      (rvEnt (Finset.Icc 1 N) (logW N) (fun n => Y (n + r)) - rvEnt (Finset.Icc 1 N) (logW N) Y) -
      (rvEnt (Finset.Icc 1 N) (logW N) (fun n => (X (n + r), Y (n + r))) -
        rvEnt (Finset.Icc 1 N) (logW N) (fun n => (X n, Y n))) := by
    unfold rvMutInfo rvCondEnt; ring
  rw [hrew]
  have htri : ∀ u v z : ℝ, |u + v - z| ≤ |u| + |v| + |z| := fun u v z => by
    have h1 : |u + v - z| = |(u + v) + (-z)| := by ring_nf
    have h2 := abs_add_le (u + v) (-z)
    have h3 := abs_add_le u v
    rw [abs_neg] at h2
    linarith only [h1, h2, h3]
  calc
    |(rvEnt (Finset.Icc 1 N) (logW N) (fun n => X (n + r)) - rvEnt (Finset.Icc 1 N) (logW N) X) +
        (rvEnt (Finset.Icc 1 N) (logW N) (fun n => Y (n + r)) - rvEnt (Finset.Icc 1 N) (logW N) Y) -
        (rvEnt (Finset.Icc 1 N) (logW N) (fun n => (X (n + r), Y (n + r))) -
          rvEnt (Finset.Icc 1 N) (logW N) (fun n => (X n, Y n)))|
      ≤ |rvEnt (Finset.Icc 1 N) (logW N) (fun n => X (n + r)) - rvEnt (Finset.Icc 1 N) (logW N) X| +
        |rvEnt (Finset.Icc 1 N) (logW N) (fun n => Y (n + r)) - rvEnt (Finset.Icc 1 N) (logW N) Y| +
        |rvEnt (Finset.Icc 1 N) (logW N) (fun n => (X (n + r), Y (n + r))) -
          rvEnt (Finset.Icc 1 N) (logW N) (fun n => (X n, Y n))| := htri _ _ _
    _ ≤ 2 * (Fintype.card α : ℝ) * Real.sqrt (3 * (r : ℝ) / logH N) +
        2 * (Fintype.card β : ℝ) * Real.sqrt (3 * (r : ℝ) / logH N) +
        2 * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) *
          Real.sqrt (3 * (r : ℝ) / logH N) := by linarith only [hX, hY, hXY]
    _ = _ := by ring

/-- Single-prime Pinsker decoupling via Tao's shift trick over all residues `a : Fin p`. -/
lemma single_prime_pinsker_decouple {q c h P p N : ℕ}
    (hq : 1 ≤ q) (hh : 1 ≤ h) (hP : 1 ≤ P) (hN : 1 ≤ N)
    (hp_mem : p ∈ primeBand q P) :
    |∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n -
      ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n| ≤
      Real.sqrt (2 * rvMutInfo (Finset.Icc 1 N) (logW N)
        (fun n => (⟨n % p, Nat.mod_lt n (mem_primeBand.mp hp_mem).2.2.1.pos⟩ : Fin p))
        (localBlock q (4 * P * h) hq)) +
      (6 * ((p : ℝ) ^ 2 + (p : ℝ) + 1)) / logH N := by
  obtain ⟨hpP, hp2P, hp_prime, hpq⟩ := mem_primeBand.mp hp_mem
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hHpos : 0 < logH N := logH_pos hN
  let L : ℕ := 4 * P * h
  let A : ℕ → Fin p := fun n => ⟨n % p, Nat.mod_lt n hp_prime.pos⟩
  let Y : ℕ → Fin q × (Fin L → Bool) := localBlock q L hq
  let s : Fin p → ℕ := fun a => (p - a.1) % p
  have hs_lt : ∀ a : Fin p, s a < p := fun a => Nat.mod_lt _ hp_prime.pos
  have hs_iff : ∀ (a : Fin p) (n : ℕ), (n + s a) % p = 0 ↔ n % p = a.1 := by
    intro a n
    have ha : a.1 < p := a.2
    have hsum_mod : (a.1 + s a) % p = 0 := by
      dsimp [s]
      by_cases ha0 : a.1 = 0
      · simp [ha0]
      · rw [Nat.mod_eq_of_lt (by omega : p - a.1 < p), Nat.add_sub_cancel' ha.le, Nat.mod_self]
    constructor
    · intro h0
      have hns : (n % p + s a) % p = 0 := by
        rw [Nat.mod_add_mod]; exact h0
      have hnlt : n % p < p := Nat.mod_lt n hp_prime.pos
      have hslt : s a < p := hs_lt a
      by_cases hs0 : s a = 0
      · rw [hs0, add_zero, Nat.mod_eq_of_lt hnlt] at hns
        rw [hs0, add_zero, Nat.mod_eq_of_lt ha] at hsum_mod
        omega
      · have hs_pos : 1 ≤ s a := by omega
        have h1 : n % p + s a = p := by
          have : n % p + s a < 2 * p := by omega
          rcases Nat.dvd_of_mod_eq_zero hns with ⟨k, hk⟩
          have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
          have hk2 : k < 2 := by
            by_contra hge
            have : 2 * p ≤ p * k := by nlinarith
            omega
          have hk1 : k = 1 := by omega
          subst hk1; omega
        have h2 : a.1 + s a = p := by
          have : a.1 + s a < 2 * p := by omega
          rcases Nat.dvd_of_mod_eq_zero hsum_mod with ⟨k, hk⟩
          have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
          have hk2 : k < 2 := by
            by_contra hge
            have : 2 * p ≤ p * k := by nlinarith
            omega
          have hk1 : k = 1 := by omega
          subst hk1; omega
        omega
    · intro hna
      rw [← Nat.mod_add_mod, hna]
      exact hsum_mod
  have hs_lt_L : ∀ a : Fin p, s a < L := fun a => by
    have h1 : s a < p := hs_lt a
    dsimp [L]; nlinarith
  have hsph_lt_L : ∀ a : Fin p, s a + p * h < L := fun a => by
    have h1 : s a < p := hs_lt a
    dsimp [L]; nlinarith
  let φ : Fin p → (Fin q × (Fin L → Bool)) → ℝ :=
    fun a y =>
      (if (y.1.1 + s a) % q = c % q then boolSign (y.2 ⟨s a, hs_lt_L a⟩) else 0) *
        boolSign (y.2 ⟨s a + p * h, hsph_lt_L a⟩)
  have hφ_le : ∀ a y, |φ a y| ≤ 1 := by
    intro a y
    dsimp [φ]
    rw [abs_mul, abs_boolSign, mul_one]
    split_ifs
    · rw [abs_boolSign]
    · norm_num
  have hφ_eval : ∀ (a : Fin p) (n : ℕ), 1 ≤ n → φ a (Y n) = apCorr q c (p * h) (n + s a) := by
    intro a n hn1
    dsimp [φ, Y, localBlock, apCorr]
    have hmod : (n % q + s a) % q = (n + s a) % q := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod, boolSign_lamBool (by omega), boolSign_lamBool (by omega), add_assoc]
  -- Step 1: Prime dilation
  have hstep1 :
      |∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n -
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
          logW N n * (p : ℝ) * apCorr q c (p * h) n| ≤
        (Real.log (p : ℝ) + 2) / logH N := by
    have hdil := log_prime_dilation hp2 hN (apCorr q c h) (abs_apCorr_le_one q c h)
    have hrew :
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
            logW N n * (p : ℝ) * apCorr q c h (n / p) =
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
            logW N n * (p : ℝ) * apCorr q c (p * h) n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [apCorr_div_prime hp_prime hpq (Finset.mem_filter.mp hn).2]
    rw [← hrew]
    exact hdil
  have hmul_p_eq :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
          logW N n * (p : ℝ) * apCorr q c (p * h) n =
        ∑ _a : Fin p, ∑ n ∈ Finset.Icc 1 N,
          logW N n * (if n % p = 0 then apCorr q c (p * h) n else 0) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    have hfilt :
        ∑ n ∈ Finset.Icc 1 N,
            (p : ℝ) * (logW N n * (if n % p = 0 then apCorr q c (p * h) n else 0)) =
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % p = 0),
            (p : ℝ) * (logW N n * apCorr q c (p * h) n) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    rw [hfilt]
    have hset : (Finset.Icc 1 N).filter (fun n => p ∣ n) =
        (Finset.Icc 1 N).filter (fun n => n % p = 0) := by
      ext n; simp only [Finset.mem_filter, Nat.dvd_iff_mod_eq_zero]
    rw [hset]
    refine Finset.sum_congr rfl fun n _ => by ring
  -- Step 2: Shift each a : Fin p from (n % p = 0) to (n % p = a)
  have hstep2 :
      |∑ _a : Fin p, ∑ n ∈ Finset.Icc 1 N,
            logW N n * (if n % p = 0 then apCorr q c (p * h) n else 0) -
        ∑ a : Fin p, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => A n = a),
            logW N n * φ a (Y n)| ≤
        (p : ℝ) * (3 * (p : ℝ) / logH N) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ a : Fin p,
          |∑ n ∈ Finset.Icc 1 N,
              logW N n * (if n % p = 0 then apCorr q c (p * h) n else 0) -
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n => A n = a),
              logW N n * φ a (Y n)|
        ≤ ∑ _a : Fin p, (3 * (p : ℝ) / logH N) := by
            refine Finset.sum_le_sum fun a _ => ?_
            let u : ℕ → ℝ := fun m => if m % p = 0 then apCorr q c (p * h) m else 0
            have hu : ∀ m, |u m| ≤ 1 := fun m => by
              dsimp [u]; split_ifs
              · exact abs_apCorr_le_one q c (p * h) m
              · norm_num
            have hshift := log_shift_diff (r := s a) hN u hu
            have hfilt :
                ∑ n ∈ (Finset.Icc 1 N).filter (fun n => A n = a), logW N n * φ a (Y n) =
                  ∑ n ∈ Finset.Icc 1 N, logW N n * u (n + s a) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun n hn => ?_
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              dsimp [u, A]
              rw [hφ_eval a n hn1]
              by_cases hna : n % p = a.1
              · have ha_eq : (⟨n % p, Nat.mod_lt n hp_prime.pos⟩ : Fin p) = a := Fin.ext hna
                rw [ite_eq_left ha_eq, ite_eq_left ((hs_iff a n).mpr hna)]
              · have ha_ne : (⟨n % p, Nat.mod_lt n hp_prime.pos⟩ : Fin p) ≠ a :=
                  fun h => hna (congrArg Fin.val h)
                rw [ite_eq_right ha_ne, ite_eq_right (mt (hs_iff a n).mp hna), mul_zero]
            rw [hfilt, abs_sub_comm]
            refine hshift.trans ?_
            refine div_le_div_of_nonneg_right ?_ hHpos.le
            have hle : (s a : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs_lt a).le
            linarith
      _ = (p : ℝ) * (3 * (p : ℝ) / logH N) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Step 3: Pinsker decoupling on A and Y
  have hstep3 :
      |∑ a : Fin p, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => A n = a), logW N n * φ a (Y n) -
        ∑ a : Fin p, push (Finset.Icc 1 N) (logW N) A a *
          ∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n)| ≤
        Real.sqrt (2 * rvMutInfo (Finset.Icc 1 N) (logW N) A Y) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact rvMutInfo_pinsker (Finset.Icc 1 N) (logW N)
      (fun n _ => logW_nonneg N n hN) (sum_logW hN) A Y φ hφ_le
  -- Step 4: Replace push A a by 1 / p
  have hstep4 :
      |∑ a : Fin p, push (Finset.Icc 1 N) (logW N) A a *
            ∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n) -
        ∑ a : Fin p, (p : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n)| ≤
        (p : ℝ) * ((Real.log (p : ℝ) + 2) / logH N) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ a : Fin p,
          |push (Finset.Icc 1 N) (logW N) A a * ∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n) -
            (p : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n)|
        ≤ ∑ _a : Fin p, ((Real.log (p : ℝ) + 2) / logH N) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [← sub_mul, abs_mul]
            have h1 := push_mod_near_unif (M := p) (N := N) (by omega) hN a
            have h2 : |∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n)| ≤ 1 := by
              calc
                |∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n)|
                  ≤ ∑ n ∈ Finset.Icc 1 N, |logW N n * φ a (Y n)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ n ∈ Finset.Icc 1 N, logW N n := by
                    refine Finset.sum_le_sum fun n _ => ?_
                    have hwnn := logW_nonneg N n hN
                    rw [abs_mul, abs_of_nonneg hwnn]
                    nlinarith [hwnn, hφ_le a (Y n), abs_nonneg (φ a (Y n))]
                _ = 1 := sum_logW hN
            calc
              |push (Finset.Icc 1 N) (logW N) A a - (p : ℝ)⁻¹| *
                  |∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n)|
                ≤ ((Real.log (p : ℝ) + 2) / logH N) * 1 := by gcongr
              _ = (Real.log (p : ℝ) + 2) / logH N := mul_one _
      _ = (p : ℝ) * ((Real.log (p : ℝ) + 2) / logH N) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Step 5: Unshift φ a (Y n) = apCorr q c (p*h) (n + s a) back to apCorr q c (p*h) n
  have hstep5 :
      |∑ a : Fin p, (p : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n) -
        ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n| ≤
        3 * (p : ℝ) / logH N := by
    have hconst :
        ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n =
          ∑ _a : Fin p, (p : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ a : Fin p,
          |(p : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n) -
            (p : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n|
        ≤ ∑ _a : Fin p, (p : ℝ)⁻¹ * (3 * (p : ℝ) / logH N) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp_pos)]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp_pos.le)
            have hrew :
                ∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n) =
                  ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) (n + s a) :=
              Finset.sum_congr rfl fun n hn => by rw [hφ_eval a n (Finset.mem_Icc.mp hn).1]
            rw [hrew]
            refine (log_shift_diff (r := s a) hN (apCorr q c (p * h))
              (abs_apCorr_le_one q c (p * h))).trans ?_
            refine div_le_div_of_nonneg_right ?_ hHpos.le
            have hle : (s a : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs_lt a).le
            linarith
      _ = 3 * (p : ℝ) / logH N := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
  -- Combine all 5 steps
  have hlogp_le : Real.log (p : ℝ) ≤ (p : ℝ) := by
    have := Real.log_le_sub_one_of_pos hp_pos
    linarith
  have hcomb :
      |∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n -
        ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n| ≤
        (Real.log (p : ℝ) + 2) / logH N +
        (p : ℝ) * (3 * (p : ℝ) / logH N) +
        Real.sqrt (2 * rvMutInfo (Finset.Icc 1 N) (logW N) A Y) +
        (p : ℝ) * ((Real.log (p : ℝ) + 2) / logH N) +
        3 * (p : ℝ) / logH N := by
    have ht : ∀ x0 x1 x2 x3 x4 x5 : ℝ,
        |x0 - x5| ≤ |x0 - x1| + |x1 - x2| + |x2 - x3| + |x3 - x4| + |x4 - x5| := by
      intro x0 x1 x2 x3 x4 x5
      linarith only [abs_sub_le x0 x1 x5, abs_sub_le x1 x2 x5,
        abs_sub_le x2 x3 x5, abs_sub_le x3 x4 x5]
    rw [hmul_p_eq] at hstep1
    have htri := ht
      (∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n)
      (∑ _a : Fin p, ∑ n ∈ Finset.Icc 1 N,
        logW N n * (if n % p = 0 then apCorr q c (p * h) n else 0))
      (∑ a : Fin p, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => A n = a),
        logW N n * φ a (Y n))
      (∑ a : Fin p, push (Finset.Icc 1 N) (logW N) A a *
        ∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n))
      (∑ a : Fin p, (p : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, logW N n * φ a (Y n))
      (∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n)
    linarith only [htri, hstep1, hstep2, hstep3, hstep4, hstep5]
  have herr :
      (Real.log (p : ℝ) + 2) / logH N +
        (p : ℝ) * (3 * (p : ℝ) / logH N) +
        (p : ℝ) * ((Real.log (p : ℝ) + 2) / logH N) +
        3 * (p : ℝ) / logH N ≤
      (6 * ((p : ℝ) ^ 2 + (p : ℝ) + 1)) / logH N := by
    have hnum :
        (Real.log (p : ℝ) + 2) + (p : ℝ) * (3 * (p : ℝ)) +
          (p : ℝ) * (Real.log (p : ℝ) + 2) + 3 * (p : ℝ) ≤
        6 * ((p : ℝ) ^ 2 + (p : ℝ) + 1) := by
      nlinarith only [hlogp_le, hp_pos]
    have hrew :
        (Real.log (p : ℝ) + 2) / logH N +
          (p : ℝ) * (3 * (p : ℝ) / logH N) +
          (p : ℝ) * ((Real.log (p : ℝ) + 2) / logH N) +
          3 * (p : ℝ) / logH N =
        ((Real.log (p : ℝ) + 2) + (p : ℝ) * (3 * (p : ℝ)) +
          (p : ℝ) * (Real.log (p : ℝ) + 2) + 3 * (p : ℝ)) / logH N := by
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum hHpos.le
  linarith only [hcomb, herr]

/-- Divergent `1 / ((m + 2) * log (m + 2))` finite sum lower bound via `log (log (M + 2))`. -/
lemma sum_inv_mul_log_ge (M : ℕ) :
    Real.log (Real.log ((M + 2 : ℕ) : ℝ)) - Real.log (Real.log 2) ≤
      ∑ m ∈ Finset.range M, 1 / (((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ)) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hlog_pos : 0 < Real.log ((k + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hlog_succ_pos : 0 < Real.log ((k + 3 : ℕ) : ℝ) := Real.log_pos (by push_cast; linarith)
    have hstep :
        Real.log (Real.log ((k + 3 : ℕ) : ℝ)) - Real.log (Real.log ((k + 2 : ℕ) : ℝ)) ≤
          1 / (((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) := by
      have h1 : Real.log (Real.log ((k + 3 : ℕ) : ℝ)) - Real.log (Real.log ((k + 2 : ℕ) : ℝ)) ≤
          (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) /
            Real.log ((k + 2 : ℕ) : ℝ) := by
        rw [← Real.log_div hlog_succ_pos.ne' hlog_pos.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hlog_succ_pos hlog_pos)
        have heq : Real.log ((k + 3 : ℕ) : ℝ) / Real.log ((k + 2 : ℕ) : ℝ) - 1 =
            (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) /
              Real.log ((k + 2 : ℕ) : ℝ) := by
          field_simp [hlog_pos.ne']
        linarith only [hle, heq]
      have h2 : Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ) ≤
          1 / ((k + 2 : ℕ) : ℝ) := by
        have hpos2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by linarith
        have hpos3 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by push_cast; linarith
        rw [← Real.log_div hpos3.ne' hpos2.ne']
        have hle := Real.log_le_sub_one_of_pos (div_pos hpos3 hpos2)
        have heq : ((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = 1 / ((k + 2 : ℕ) : ℝ) := by
          push_cast; field_simp [hpos2.ne']; ring
        linarith only [hle, heq]
      calc
        Real.log (Real.log ((k + 3 : ℕ) : ℝ)) - Real.log (Real.log ((k + 2 : ℕ) : ℝ))
          ≤ (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) /
              Real.log ((k + 2 : ℕ) : ℝ) := h1
        _ ≤ (1 / ((k + 2 : ℕ) : ℝ)) / Real.log ((k + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right h2 hlog_pos.le
        _ = 1 / (((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) := by rw [div_div]
    have hsucc : ((k + 1 + 2 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hsucc]
    linarith only [ih, hstep]

/-- Tao's recursive scale sequence `P_{m+1} = K_m * P_m` with `K_m = ⌈C₁ * log (2 P_m)⌉ + 2`. -/
def scaleP (P0 : ℕ) (C1 : ℝ) : ℕ → ℕ
  | 0 => P0
  | m + 1 => (Nat.ceil (C1 * Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ)) + 2) * scaleP P0 C1 m

def scaleK (P0 : ℕ) (C1 : ℝ) (m : ℕ) : ℕ :=
  Nat.ceil (C1 * Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ)) + 2

lemma scaleP_succ (P0 : ℕ) (C1 : ℝ) (m : ℕ) :
    scaleP P0 C1 (m + 1) = scaleK P0 C1 m * scaleP P0 C1 m := rfl

lemma scaleK_ge_two (P0 : ℕ) (C1 : ℝ) (m : ℕ) : 2 ≤ scaleK P0 C1 m := by
  unfold scaleK; omega

lemma scaleP_ge (P0 : ℕ) (C1 : ℝ) (m : ℕ) : P0 ≤ scaleP P0 C1 m := by
  induction m with
  | zero => exact le_rfl
  | succ k ih =>
    rw [scaleP_succ]
    have hK := scaleK_ge_two P0 C1 k
    nlinarith

/-- Growth bound `log (2 * P_m) ≤ A * (m + 2) * log (m + 2)` for Tao's recursive scales. -/
lemma log_scaleP_le (P0 : ℕ) (hP0 : 16 ≤ P0) (C1 : ℝ) (hC1 : 0 < C1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ m : ℕ,
      Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ) ≤
        A * ((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ) := by
  let D : ℝ := max (C1 + 3) 2
  have hDC1 : C1 + 3 ≤ D := le_max_left _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := max (Real.log ((2 * P0 : ℕ) : ℝ) / (2 * Real.log 2)) (max (2 * D) 256)
  have hA256 : 256 ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hA2D : 2 * D ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hAbase : Real.log ((2 * P0 : ℕ) : ℝ) / (2 * Real.log 2) ≤ A := le_max_left _ _
  refine ⟨A, by linarith, ?_⟩
  intro m
  induction m with
  | zero =>
    change Real.log ((2 * P0 : ℕ) : ℝ) ≤ A * (2 : ℝ) * Real.log 2
    have h1 := mul_le_mul_of_nonneg_right hAbase (by positivity : 0 ≤ 2 * Real.log 2)
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    linarith
  | succ k ih =>
    set P := scaleP P0 C1 k
    set K := scaleK P0 C1 k
    have hP16 : 16 ≤ P := le_trans hP0 (scaleP_ge P0 C1 k)
    have h2P_pos : (0 : ℝ) < ((2 * P : ℕ) : ℝ) := by positivity
    have hlog2P_ge1 : (1 : ℝ) ≤ Real.log ((2 * P : ℕ) : ℝ) := by
      have he : Real.exp 1 ≤ ((2 * P : ℕ) : ℝ) := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : (32 : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by exact_mod_cast (by omega : 32 ≤ 2 * P)
        linarith
      exact (Real.le_log_iff_exp_le h2P_pos).mpr he
    have hK_le : (K : ℝ) ≤ D * Real.log ((2 * P : ℕ) : ℝ) := by
      have hceil : (Nat.ceil (C1 * Real.log ((2 * P : ℕ) : ℝ)) : ℝ) <
          C1 * Real.log ((2 * P : ℕ) : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hK_def : (K : ℝ) = (Nat.ceil (C1 * Real.log ((2 * P : ℕ) : ℝ)) : ℝ) + 2 := by
        dsimp [K, scaleK]; push_cast; ring
      nlinarith only [hceil, hK_def, hlog2P_ge1, hDC1]
    have hK_pos : (0 : ℝ) < (K : ℝ) := by
      exact_mod_cast (by have := scaleK_ge_two P0 C1 k; omega : 0 < K)
    have hlog_step :
        Real.log ((2 * scaleP P0 C1 (k + 1) : ℕ) : ℝ) =
          Real.log ((2 * P : ℕ) : ℝ) + Real.log (K : ℝ) := by
      have hcast : ((2 * scaleP P0 C1 (k + 1) : ℕ) : ℝ) = ((2 * P : ℕ) : ℝ) * (K : ℝ) := by
        rw [scaleP_succ]; push_cast; ring
      rw [hcast, Real.log_mul h2P_pos.ne' hK_pos.ne']
    let t : ℝ := ((k + 2 : ℕ) : ℝ)
    have ht2 : (2 : ℝ) ≤ t := by dsimp [t]; exact_mod_cast (by omega : 2 ≤ k + 2)
    have hlogt_ge_half : (1 / 2 : ℝ) < Real.log t := by
      have h1 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have h2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
      linarith
    have hlogt_le_t : Real.log t ≤ t := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < t)
      linarith
    have hDA_le : D * Real.log ((2 * P : ℕ) : ℝ) ≤ A ^ 2 * t ^ 2 := by
      have hDA : D ≤ A := by linarith
      have h1 : D * Real.log ((2 * P : ℕ) : ℝ) ≤ A * (A * t * Real.log t) := by
        have hnn1 : 0 ≤ Real.log ((2 * P : ℕ) : ℝ) := by linarith
        have hnn2 : 0 ≤ A := by linarith
        calc
          D * Real.log ((2 * P : ℕ) : ℝ) ≤ A * Real.log ((2 * P : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hDA hnn1
          _ ≤ A * (A * t * Real.log t) := mul_le_mul_of_nonneg_left ih hnn2
      have h2 : A * (A * t * Real.log t) ≤ A ^ 2 * t ^ 2 := by
        have hnn : 0 ≤ A * A * t := by positivity
        nlinarith only [hlogt_le_t, hnn]
      exact h1.trans h2
    have hlogK_le : Real.log (K : ℝ) ≤ A * Real.log t := by
      have h1 : Real.log (K : ℝ) ≤ Real.log (A ^ 2 * t ^ 2) :=
        Real.log_le_log hK_pos (hK_le.trans hDA_le)
      have h2 : Real.log (A ^ 2 * t ^ 2) = 2 * Real.log A + 2 * Real.log t := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      have hlogA_le : 2 * Real.log A ≤ (A / 2) * Real.log t := by
        have hsqA : Real.log A ≤ 2 * Real.sqrt A := by
          have hspos : 0 < Real.sqrt A := Real.sqrt_pos.mpr (by linarith)
          have hle := Real.log_le_sub_one_of_pos hspos
          rw [Real.log_sqrt (by linarith)] at hle
          linarith
        have h16_le : (16 : ℝ) ≤ Real.sqrt A := Real.le_sqrt_of_sq_le (by linarith)
        have hsq_sq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt (by linarith)
        have h8sqrt : 16 * Real.sqrt A ≤ A := by nlinarith only [h16_le, hsq_sq]
        have h4logA : 8 * Real.log A ≤ A := by linarith only [hsqA, h8sqrt]
        nlinarith only [h4logA, hlogt_ge_half, hA256]
      have h2logt : 2 * Real.log t ≤ (A / 2) * Real.log t := by
        nlinarith only [hA256, hlogt_ge_half]
      linarith only [h1, h2, hlogA_le, h2logt]
    have hgain : A * t * Real.log t + A * Real.log t ≤
        A * ((k + 1 + 2 : ℕ) : ℝ) * Real.log ((k + 1 + 2 : ℕ) : ℝ) := by
      have ht1 : ((k + 1 + 2 : ℕ) : ℝ) = t + 1 := by dsimp [t]; push_cast; ring
      have hlog_mono : Real.log t ≤ Real.log (t + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [ht1]
      have h1 : (t + 1) * Real.log t ≤ (t + 1) * Real.log (t + 1) :=
        mul_le_mul_of_nonneg_left hlog_mono (by linarith)
      nlinarith only [h1, hA256]
    linarith only [hlog_step, ih, hlogK_le, hgain]

/-- Subadditivity of joint entropy over `Fin m` random variables. -/
private lemma rvEnt_fin_le_sum {β : Type*} [Fintype β] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1) :
    ∀ (m : ℕ) (F : Fin m → ℕ → β),
      rvEnt Ω w (fun n (j : Fin m) => F j n) ≤ ∑ j : Fin m, rvEnt Ω w (F j) := by
  intro m
  induction m with
  | zero =>
    intro F
    have hcard : Fintype.card (Fin 0 → β) = 1 := by simp
    have : Nonempty (Fin 0 → β) := ⟨fun j => Fin.elim0 j⟩
    have hle := rvEnt_le_log_card Ω w hw hsum (fun n (j : Fin 0) => F j n)
    rw [hcard, Nat.cast_one, Real.log_one] at hle
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact hle
  | succ m ih =>
    intro F
    let F' : Fin m → ℕ → β := fun j => F j.castSucc
    let e : (β × (Fin m → β)) ≃ (Fin (m + 1) → β) :=
      { toFun := fun ⟨b, f⟩ => Fin.snoc f b
        invFun := fun g => (g (Fin.last m), fun j => g j.castSucc)
        left_inv := fun ⟨b, f⟩ => by ext <;> simp
        right_inv := fun g => by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp
          · intro i; simp }
    have heq : rvEnt Ω w (fun n (j : Fin (m + 1)) => F j n) =
        rvEnt Ω w (fun n => (F (Fin.last m) n, fun j : Fin m => F' j n)) := by
      have hcomp : (fun n (j : Fin (m + 1)) => F j n) =
          (fun n => e (F (Fin.last m) n, fun j : Fin m => F' j n)) := by
        funext n j
        refine Fin.lastCases ?_ ?_ j
        · simp [e]
        · intro i; simp [e, F']
      rw [hcomp]
      exact rvEnt_eq_of_equiv Ω w _ e
    rw [heq, Fin.sum_univ_castSucc]
    have hpair := rvEnt_pair_le_add Ω w hw hsum (F (Fin.last m)) (fun n (j : Fin m) => F' j n)
    linarith only [hpair, ih F']

/-- CRT bound: `∑_{p ∈ S} I(n % p ; Y) ≤ 2 M √((log M + 2) / logH N) + I(n % M ; Y)`. -/
private lemma sum_mutInfo_primeBand_le {q P N : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (hN : 1 ≤ N) (Y : ℕ → β) :
    let S := primeBand q P
    let M := ∏ p ∈ S, p
    ∑ p : ↥S, rvMutInfo (Finset.Icc 1 N) (logW N)
        (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1)) Y ≤
      2 * (M : ℝ) * Real.sqrt ((Real.log (M : ℝ) + 2) / logH N) +
        rvMutInfo (Finset.Icc 1 N) (logW N)
          (fun n => (⟨n % M, Nat.mod_lt n (primeBand_prod_pos q P)⟩ : Fin M)) Y := by
  intro S M
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (mem_primeBand.mp hp).2.2.1
  have hM_pos : 0 < M := primeBand_prod_pos q P
  let Ω := Finset.Icc 1 N
  let w := logW N
  have hw : ∀ n ∈ Ω, 0 ≤ w n := fun n _ => logW_nonneg N n hN
  have hsum : ∑ n ∈ Ω, w n = 1 := sum_logW hN
  have : ∀ p : ↥S, Nonempty (Fin p.1) := fun p => ⟨⟨0, (hS_prime p.1 p.2).pos⟩⟩
  have hjoint := sum_mutInfo_le_joint_add_deficit Ω w hw hsum
    (ι := ↥S) (α := fun p => Fin p.1)
    (fun p n => (⟨n % p.1, Nat.mod_lt n (hS_prime p.1 p.2).pos⟩ : Fin p.1))
    Y Finset.univ
  have hsum_log :
      ∑ p : ↥S, Real.log (Fintype.card (Fin p.1) : ℝ) = Real.log (M : ℝ) := by
    simp only [Fintype.card_fin]
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun p => Real.log (p : ℝ))]
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp; exact_mod_cast (hS_prime p hp).ne_zero
  let eU : (∀ p : ↥(Finset.univ : Finset ↥S), Fin p.1.1) ≃ (∀ p : ↥S, Fin p.1) :=
    { toFun := fun f p => f ⟨p, Finset.mem_univ p⟩
      invFun := fun g p => g p.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hent_eq :
      rvEnt Ω w (fun n (p : ↥(Finset.univ : Finset ↥S)) =>
          (⟨n % p.1.1, Nat.mod_lt n (hS_prime p.1.1 p.1.2).pos⟩ : Fin p.1.1)) =
        rvEnt Ω w (fun n => (⟨n % M, Nat.mod_lt n hM_pos⟩ : Fin M)) := by
    have h1 := rvEnt_eq_of_equiv Ω w
      (fun n (p : ↥(Finset.univ : Finset ↥S)) =>
        (⟨n % p.1.1, Nat.mod_lt n (hS_prime p.1.1 p.1.2).pos⟩ : Fin p.1.1)) eU
    rw [← h1]
    exact rvEnt_primes_mod_eq_prod hS_prime Ω w
  have hmi_eq :
      rvMutInfo Ω w (fun n (p : ↥(Finset.univ : Finset ↥S)) =>
          (⟨n % p.1.1, Nat.mod_lt n (hS_prime p.1.1 p.1.2).pos⟩ : Fin p.1.1)) Y =
        rvMutInfo Ω w (fun n => (⟨n % M, Nat.mod_lt n hM_pos⟩ : Fin M)) Y := by
    have h1 := rvMutInfo_eq_of_equiv_left Ω w
      (fun n (p : ↥(Finset.univ : Finset ↥S)) =>
        (⟨n % p.1.1, Nat.mod_lt n (hS_prime p.1.1 p.1.2).pos⟩ : Fin p.1.1)) Y eU
    rw [← h1]
    exact rvMutInfo_primes_mod_eq_prod hS_prime Ω w Y
  have hdef := log_mod_ent_deficit (M := M) (N := N) hM_pos hN
  rw [hsum_log, hent_eq, hmi_eq] at hjoint
  linarith only [hjoint, hdef]

/-- K-block entropy decrement + subadditivity slack for `A = n % M` and `Y = localBlock q L`. -/
private lemma kblock_ent_decrement_step {q P L K N : ℕ} (hq : 1 ≤ q) (hL : 1 ≤ L)
    (hK : 1 ≤ K) (hN : 1 ≤ N) :
    let M := ∏ p ∈ primeBand q P, p
    let Ω := Finset.Icc 1 N
    let w := logW N
    let A : ℕ → Fin M := fun n => ⟨n % M, Nat.mod_lt n (primeBand_prod_pos q P)⟩
    let Y : ℕ → Fin q × (Fin L → Bool) := localBlock q L hq
    let cardY : ℝ := (Fintype.card (Fin q × (Fin L → Bool)) : ℝ)
    ((K : ℝ) * rvMutInfo Ω w A Y ≤
        2 * (P : ℝ) +
        (K : ℝ) * rvEnt Ω w Y - rvEnt Ω w (localBlock q (K * L) hq) +
        (K : ℝ) * (2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) + 2 * cardY) *
          Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) ∧
    (0 ≤ rvEnt Ω w Y / (L : ℝ) - rvEnt Ω w (localBlock q (K * L) hq) / ((K * L : ℕ) : ℝ) +
        (2 * cardY / (L : ℝ)) * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) := by
  intro M Ω w A Y cardY
  have hS_prime : ∀ p ∈ primeBand q P, p.Prime := fun p hp => (mem_primeBand.mp hp).2.2.1
  have hM_pos : 0 < M := primeBand_prod_pos q P
  have hHpos : 0 < logH N := logH_pos hN
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hKr_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hw : ∀ n ∈ Ω, 0 ≤ w n := fun n _ => logW_nonneg N n hN
  have hsum : ∑ n ∈ Ω, w n = 1 := sum_logW hN
  let B : Fin K → ℕ → Fin q × (Fin L → Bool) := fun j n => Y (n + j.1 * L)
  have hH_blocks : rvEnt Ω w (fun n (j : Fin K) => B j n) = rvEnt Ω w (localBlock q (K * L) hq) :=
    rvEnt_localBlock_blocks_eq q L K hq hL hK Ω w hw hsum
  have hH_diff_sum :
      ∑ j : Fin K, rvEnt Ω w (B j) ≤
        (K : ℝ) * rvEnt Ω w Y +
        (K : ℝ) * (2 * cardY * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) := by
    have hper : ∀ j : Fin K,
        rvEnt Ω w (B j) ≤
          rvEnt Ω w Y + 2 * cardY * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) := by
      intro j
      have hsd := rvEnt_shift_diff (r := j.1 * L) hN Y
      have hjL : ((j.1 * L : ℕ) : ℝ) ≤ ((K * L : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right L j.2.le
      have hsq : Real.sqrt (3 * ((j.1 * L : ℕ) : ℝ) / logH N) ≤
          Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hHpos.le)
      have hle := (le_abs_self _).trans hsd
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * cardY)
      dsimp [cardY, B] at hle hmul ⊢
      linarith only [hle, hmul]
    calc
      ∑ j : Fin K, rvEnt Ω w (B j)
        ≤ ∑ _j : Fin K, (rvEnt Ω w Y +
            2 * cardY * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) :=
          Finset.sum_le_sum fun j _ => hper j
      _ = (K : ℝ) * (rvEnt Ω w Y +
            2 * cardY * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by ring
  constructor
  · have hdec := sum_mutInfo_le_ent_decrement Ω w hw hsum A K B
    have hHA : rvEnt Ω w A ≤ 2 * (P : ℝ) := by
      have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
      have h1 := rvEnt_le_log_card Ω w hw hsum A
      rw [Fintype.card_fin] at h1
      have h2 : Real.log (M : ℝ) ≤ 2 * (P : ℝ) := by
        have hsumlog := primeBand_log_sum_le q P
        have heq : ∑ p ∈ primeBand q P, Real.log (p : ℝ) = Real.log (M : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro p hp; exact_mod_cast (hS_prime p hp).ne_zero
        linarith only [hsumlog, heq]
      linarith only [h1, h2]
    have hI_diff : ∀ j : Fin K,
        rvMutInfo Ω w A Y - rvMutInfo Ω w A (B j) ≤
          2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) *
            Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) := by
      intro j
      have heq := rvMutInfo_mod_shift (M := M) (r := j.1 * L) hM_pos Ω w Y
      have hsd := rvMutInfo_shift_diff (r := j.1 * L) hN A Y
      rw [Fintype.card_fin] at hsd
      have hjL : ((j.1 * L : ℕ) : ℝ) ≤ ((K * L : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right L j.2.le
      have hsq : Real.sqrt (3 * ((j.1 * L : ℕ) : ℝ) / logH N) ≤
          Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hHpos.le)
      have h1 : rvMutInfo Ω w A Y - rvMutInfo Ω w (fun n => A (n + j.1 * L)) (B j) ≤
          2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) *
            Real.sqrt (3 * ((j.1 * L : ℕ) : ℝ) / logH N) := by
        have := (abs_le.mp hsd).1
        dsimp [cardY, B] at this ⊢
        linarith
      rw [heq]
      exact h1.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hsumI :
        (K : ℝ) * rvMutInfo Ω w A Y - ∑ j : Fin K, rvMutInfo Ω w A (B j) ≤
          (K : ℝ) * (2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) *
            Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) := by
      have hrew :
          (K : ℝ) * rvMutInfo Ω w A Y - ∑ j : Fin K, rvMutInfo Ω w A (B j) =
            ∑ j : Fin K, (rvMutInfo Ω w A Y - rvMutInfo Ω w A (B j)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hrew]
      calc
        ∑ j : Fin K, (rvMutInfo Ω w A Y - rvMutInfo Ω w A (B j))
          ≤ ∑ _j : Fin K, (2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) *
              Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) :=
            Finset.sum_le_sum fun j _ => hI_diff j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hH_blocks] at hdec
    linarith only [hdec, hHA, hsumI, hH_diff_sum]
  · have h1 := rvEnt_fin_le_sum Ω w hw hsum K B
    rw [hH_blocks] at h1
    have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right (h1.trans hH_diff_sum) hKL_pos.le
    have heq :
        ((K : ℝ) * rvEnt Ω w Y +
          (K : ℝ) * (2 * cardY * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N))) /
          ((K * L : ℕ) : ℝ) =
        rvEnt Ω w Y / (L : ℝ) +
          (2 * cardY / (L : ℝ)) * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) := by
      rw [Nat.cast_mul]; field_simp [hKr_pos.ne', hLr_pos.ne']
    linarith only [hdiv, heq]

/-- K-block entropy decrement + subadditivity slack for `A(n) = n % M` and `Y = localBlock q L`. -/
private lemma kblock_ent_decrement_bound {q P K L N : ℕ} (hq : 1 ≤ q) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hN : 1 ≤ N) :
    let S := primeBand q P
    let M := ∏ p ∈ S, p
    let Ω := Finset.Icc 1 N
    let w := logW N
    let A : ℕ → Fin M := fun n => ⟨n % M, Nat.mod_lt n (primeBand_prod_pos q P)⟩
    let Y := localBlock q L hq
    let cardY : ℝ := (Fintype.card (Fin q × (Fin L → Bool)) : ℝ)
    ((K : ℝ) * rvMutInfo Ω w A Y ≤
        2 * (P : ℝ) +
        (K : ℝ) * rvEnt Ω w Y - rvEnt Ω w (localBlock q (K * L) hq) +
        (K : ℝ) * (2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) + 2 * cardY) *
          Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) ∧
    (0 ≤ rvEnt Ω w Y / (L : ℝ) - rvEnt Ω w (localBlock q (K * L) hq) / ((K * L : ℕ) : ℝ) +
        (2 * cardY / (L : ℝ)) * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) := by
  intro S M Ω w A Y cardY
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (mem_primeBand.mp hp).2.2.1
  have hM_pos : 0 < M := primeBand_prod_pos q P
  have hHpos : 0 < logH N := logH_pos hN
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hKr_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hw : ∀ n ∈ Ω, 0 ≤ w n := fun n _ => logW_nonneg N n hN
  have hsum : ∑ n ∈ Ω, w n = 1 := sum_logW hN
  let B : Fin K → ℕ → Fin q × (Fin L → Bool) := fun j n => Y (n + j.1 * L)
  have hH_blocks : rvEnt Ω w (fun n (j : Fin K) => B j n) = rvEnt Ω w (localBlock q (K * L) hq) :=
    rvEnt_localBlock_blocks_eq q L K hq hL hK Ω w hw hsum
  have hH_diff_sum :
      ∑ j : Fin K, rvEnt Ω w (B j) ≤
        (K : ℝ) * rvEnt Ω w Y +
        (K : ℝ) * (2 * cardY * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) := by
    have hper : ∀ j : Fin K,
        rvEnt Ω w (B j) ≤
          rvEnt Ω w Y + 2 * cardY * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) := by
      intro j
      have hsd := rvEnt_shift_diff (r := j.1 * L) hN Y
      have hjL : ((j.1 * L : ℕ) : ℝ) ≤ ((K * L : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right L j.2.le
      have hsq : Real.sqrt (3 * ((j.1 * L : ℕ) : ℝ) / logH N) ≤
          Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hHpos.le)
      have hle := (le_abs_self _).trans hsd
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * cardY)
      dsimp [cardY, B] at hle hmul ⊢
      linarith only [hle, hmul]
    calc
      ∑ j : Fin K, rvEnt Ω w (B j)
        ≤ ∑ _j : Fin K, (rvEnt Ω w Y +
            2 * cardY * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) :=
          Finset.sum_le_sum fun j _ => hper j
      _ = (K : ℝ) * (rvEnt Ω w Y +
            2 * cardY * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by ring
  constructor
  · have hdec := sum_mutInfo_le_ent_decrement Ω w hw hsum A K B
    have hHA : rvEnt Ω w A ≤ 2 * (P : ℝ) := by
      have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
      have h1 := rvEnt_le_log_card Ω w hw hsum A
      rw [Fintype.card_fin] at h1
      have h2 : Real.log (M : ℝ) ≤ 2 * (P : ℝ) := by
        have hsumlog := primeBand_log_sum_le q P
        have heq : ∑ p ∈ S, Real.log (p : ℝ) = Real.log (M : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro p hp; exact_mod_cast (hS_prime p hp).ne_zero
        linarith only [hsumlog, heq]
      linarith only [h1, h2]
    have hI_diff : ∀ j : Fin K,
        rvMutInfo Ω w A Y - rvMutInfo Ω w A (B j) ≤
          2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) *
            Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) := by
      intro j
      have heq := rvMutInfo_mod_shift (M := M) (r := j.1 * L) hM_pos Ω w Y
      have hsd := rvMutInfo_shift_diff (r := j.1 * L) hN A Y
      rw [Fintype.card_fin] at hsd
      have hjL : ((j.1 * L : ℕ) : ℝ) ≤ ((K * L : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right L j.2.le
      have hsq : Real.sqrt (3 * ((j.1 * L : ℕ) : ℝ) / logH N) ≤
          Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hHpos.le)
      have h1 : rvMutInfo Ω w A Y - rvMutInfo Ω w (fun n => A (n + j.1 * L)) (B j) ≤
          2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) *
            Real.sqrt (3 * ((j.1 * L : ℕ) : ℝ) / logH N) := by
        have := (abs_le.mp hsd).1
        dsimp [cardY, B] at this ⊢
        linarith
      rw [heq]
      exact h1.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
    have hsumI :
        (K : ℝ) * rvMutInfo Ω w A Y - ∑ j : Fin K, rvMutInfo Ω w A (B j) ≤
          (K : ℝ) * (2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) *
            Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) := by
      have hrew :
          (K : ℝ) * rvMutInfo Ω w A Y - ∑ j : Fin K, rvMutInfo Ω w A (B j) =
            ∑ j : Fin K, (rvMutInfo Ω w A Y - rvMutInfo Ω w A (B j)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hrew]
      calc
        ∑ j : Fin K, (rvMutInfo Ω w A Y - rvMutInfo Ω w A (B j))
          ≤ ∑ _j : Fin K, (2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) *
              Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N)) :=
            Finset.sum_le_sum fun j _ => hI_diff j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hH_blocks] at hdec
    linarith only [hdec, hHA, hsumI, hH_diff_sum]
  · have h1 := rvEnt_fin_le_sum Ω w hw hsum K B
    rw [hH_blocks] at h1
    have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right (h1.trans hH_diff_sum) hKL_pos.le
    have heq :
        ((K : ℝ) * rvEnt Ω w Y +
          (K : ℝ) * (2 * cardY * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N))) /
          ((K * L : ℕ) : ℝ) =
        rvEnt Ω w Y / (L : ℝ) +
          (2 * cardY / (L : ℝ)) * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) := by
      rw [Nat.cast_mul]; field_simp [hKr_pos.ne', hLr_pos.ne']
    linarith only [hdiv, heq]

/-- Pure-real algebraic combination for `scale_ent_decrement_eventual` (avoids kernel `whnf` on `rvEnt`). -/
private lemma real_scale_combine
    {sumMI I hL_ent hKL_ent P K L S R M cardY err1 err2 sH cK η : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hL : 0 < L) (hP : 0 ≤ P) (hcardY : 0 ≤ cardY)
    (herr2 : 0 ≤ err2) (hsH : 0 < sH)
    (hL_div_S : L / S ≤ R)
    (hR2P : R * (2 * P / (K * L)) = cK)
    (hstep1 : sumMI ≤ 2 * M * (err1 / sH) + I)
    (hstep2 : K * I ≤ 2 * P + K * (L * hL_ent) - (K * L) * hKL_ent +
      K * (2 * (M + cardY + M * cardY) + 2 * cardY) * (err2 / sH))
    (hdec_nn : 0 ≤ hL_ent - hKL_ent + (2 * cardY / L) * (err2 / sH))
    (hCerr : ((1 / S) * (2 * M * err1 + (2 * (M + cardY + M * cardY) + 2 * cardY) * err2) +
      R * (2 * cardY / L) * err2) / sH ≤ η / 4) :
    (1 / S) * sumMI ≤ cK + R * (hL_ent - hKL_ent) + η / 4 := by
  have hI : I ≤ L * (2 * P / (K * L) + (hL_ent - hKL_ent + (2 * cardY / L) * (err2 / sH))) +
      (2 * (M + cardY + M * cardY) + 2 * cardY) * (err2 / sH) := by
    have hdiv := div_le_div_of_nonneg_right hstep2 hK.le
    have h1 : K * I / K = I := mul_div_cancel_left₀ _ hK.ne'
    have h2 : (2 * P + K * (L * hL_ent) - K * L * hKL_ent +
        K * (2 * (M + cardY + M * cardY) + 2 * cardY) * (err2 / sH)) / K =
      L * (2 * P / (K * L) + (hL_ent - hKL_ent)) +
        (2 * (M + cardY + M * cardY) + 2 * cardY) * (err2 / sH) := by
      field_simp [hK.ne', hL.ne']; ring
    have hslack : 0 ≤ L * ((2 * cardY / L) * (err2 / sH)) := by positivity
    linarith only [hdiv, h1, h2, hslack]
  have hbr_nn : 0 ≤ 2 * P / (K * L) + (hL_ent - hKL_ent + (2 * cardY / L) * (err2 / sH)) := by
    have : 0 ≤ 2 * P / (K * L) := by positivity
    linarith only [this, hdec_nn]
  have hscale := mul_le_mul_of_nonneg_right hL_div_S hbr_nn
  have htot := mul_le_mul_of_nonneg_left (hstep1.trans (add_le_add_right hI _)) (by positivity : 0 ≤ 1 / S)
  have hrew1 :
      (1 / S) * (2 * M * (err1 / sH) +
        (L * (2 * P / (K * L) + (hL_ent - hKL_ent + (2 * cardY / L) * (err2 / sH))) +
          (2 * (M + cardY + M * cardY) + 2 * cardY) * (err2 / sH))) =
      (L / S) * (2 * P / (K * L) + (hL_ent - hKL_ent + (2 * cardY / L) * (err2 / sH))) +
      (1 / S) * (2 * M * (err1 / sH) + (2 * (M + cardY + M * cardY) + 2 * cardY) * (err2 / sH)) := by
    ring
  have hrew2 :
      (1 / S) * (2 * M * (err1 / sH) + (2 * (M + cardY + M * cardY) + 2 * cardY) * (err2 / sH)) +
        R * ((2 * cardY / L) * (err2 / sH)) =
      ((1 / S) * (2 * M * err1 + (2 * (M + cardY + M * cardY) + 2 * cardY) * err2) +
        R * (2 * cardY / L) * err2) / sH := by
    ring
  have hrew3 :
      R * (2 * P / (K * L) + (hL_ent - hKL_ent + (2 * cardY / L) * (err2 / sH))) =
      R * (2 * P / (K * L)) + R * (hL_ent - hKL_ent) + R * ((2 * cardY / L) * (err2 / sH)) := by
    ring
  linarith only [htot, hrew1, hscale, hrew3, hR2P, hrew2, hCerr]

/-- Single-scale entropy decrement bound at scale `P` with multiplier `K` (`N` sufficiently large). -/
lemma scale_ent_decrement_eventual (q h P K : ℕ) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (hK : 1 ≤ K) (hP16 : 16 ≤ P)
    (hcard_lb : (P : ℝ) / (4 * (q.totient : ℝ) * Real.log ((2 * P : ℕ) : ℝ)) ≤
      ((primeBand q P).card : ℝ))
    (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, 3 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      (1 / ((primeBand q P).card : ℝ)) *
          ∑ p : ↥(primeBand q P),
            rvMutInfo (Finset.Icc 1 N) (logW N)
              (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
              (localBlock q (4 * P * h) hq) ≤
        (8 * (q.totient : ℝ) * Real.log ((2 * P : ℕ) : ℝ)) / (K : ℝ) +
        16 * (h : ℝ) * (q.totient : ℝ) * Real.log ((2 * P : ℕ) : ℝ) *
          (rvEnt (Finset.Icc 1 N) (logW N) (localBlock q (4 * P * h) hq) / ((4 * P * h : ℕ) : ℝ) -
            rvEnt (Finset.Icc 1 N) (logW N) (localBlock q (K * (4 * P * h)) hq) /
              ((K * (4 * P * h) : ℕ) : ℝ)) +
        η / 4 := by
  let S := primeBand q P
  let M : ℕ := ∏ p ∈ S, p
  have hM_pos : 0 < M := primeBand_prod_pos q P
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlog2P_pos : 0 < Real.log ((2 * P : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * P))
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hcard_lb
  let L : ℕ := 4 * P * h
  have hL_pos : 1 ≤ L := by dsimp [L]; nlinarith
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hKr_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let R : ℝ := 16 * (h : ℝ) * (q.totient : ℝ) * Real.log ((2 * P : ℕ) : ℝ)
  have hR_pos : 0 < R := by positivity
  have hLcast : (L : ℝ) = 4 * (P : ℝ) * (h : ℝ) := by dsimp [L]; push_cast; ring
  have hL_div_S : (L : ℝ) / (S.card : ℝ) ≤ R := by
    rw [div_le_iff₀ hcard_pos]
    have hmul := mul_le_mul_of_nonneg_left hcard_lb hR_pos.le
    have heq : R * ((P : ℝ) / (4 * (q.totient : ℝ) * Real.log ((2 * P : ℕ) : ℝ))) = (L : ℝ) := by
      rw [hLcast]; dsimp [R]; field_simp [hφ_pos.ne', hlog2P_pos.ne']; ring
    linarith only [hmul, heq]
  have hR2P : R * (2 * (P : ℝ) / ((K : ℝ) * (L : ℝ))) =
      (8 * (q.totient : ℝ) * Real.log ((2 * P : ℕ) : ℝ)) / (K : ℝ) := by
    rw [hLcast]; dsimp [R]
    field_simp [hKr_pos.ne', hP_pos.ne', (by positivity : (h : ℝ) ≠ 0)]; ring
  let cardY : ℝ := (Fintype.card (Fin q × (Fin L → Bool)) : ℝ)
  let err1 : ℝ := Real.sqrt (Real.log (M : ℝ) + 2)
  let err2 : ℝ := Real.sqrt (3 * ((K * L : ℕ) : ℝ))
  let C_err : ℝ :=
    (1 / (S.card : ℝ)) * (2 * (M : ℝ) * err1 + (2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) + 2 * cardY) * err2) +
    R * (2 * cardY / (L : ℝ)) * err2
  have hlogH_top : Filter.Tendsto (fun N : ℕ => Real.sqrt (logH N)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun N : ℕ => logH N) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h1
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact logH_ge_log hN
    exact Filter.tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨N1, hN1⟩ := Filter.tendsto_atTop_atTop.mp h2 (max b 0 ^ 2)
      refine ⟨N1, fun N hN => ?_⟩
      exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (hN1 N hN))
  obtain ⟨N1, hN1⟩ := Filter.tendsto_atTop_atTop.mp hlogH_top (4 * (C_err + 1) / η)
  refine ⟨max 3 N1, le_max_left _ _, ?_⟩
  intro N hN
  have hN1_le : 1 ≤ N := by omega
  have hHpos : 0 < logH N := logH_pos hN1_le
  have hsqrtH_pos : 0 < Real.sqrt (logH N) := Real.sqrt_pos.mpr hHpos
  have hCerr_le : C_err / Real.sqrt (logH N) ≤ η / 4 := by
    rw [div_le_iff₀ hsqrtH_pos]
    have hsqrtH_ge : 4 * (C_err + 1) / η ≤ Real.sqrt (logH N) := hN1 N (le_trans (le_max_right _ _) hN)
    have h1 := mul_le_mul_of_nonneg_left hsqrtH_ge (by positivity : 0 ≤ η / 4)
    have h2 : η / 4 * (4 * (C_err + 1) / η) = C_err + 1 := by field_simp [hη.ne']
    linarith only [h1, h2]
  have hstep1 := sum_mutInfo_primeBand_le (q := q) (P := P) hN1_le (localBlock q L hq)
  obtain ⟨hstep2, hdec_nn⟩ := kblock_ent_decrement_step (q := q) (P := P) (L := L) (K := K)
    hq hL_pos hK hN1_le
  dsimp only at hstep1 hstep2 hdec_nn
  have hsqrt1 : Real.sqrt ((Real.log (M : ℝ) + 2) / logH N) = err1 / Real.sqrt (logH N) :=
    Real.sqrt_div (by have : (0 : ℝ) ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos); linarith) _
  have hsqrt2 : Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) = err2 / Real.sqrt (logH N) :=
    Real.sqrt_div (by positivity) _
  change _ ≤ 2 * (M : ℝ) * Real.sqrt ((Real.log (M : ℝ) + 2) / logH N) + _ at hstep1
  change _ ≤ _ + _ - _ + (K : ℝ) * (2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) + 2 * cardY) *
    Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) at hstep2
  change 0 ≤ _ - _ + (2 * cardY / (L : ℝ)) * Real.sqrt (3 * ((K * L : ℕ) : ℝ) / logH N) at hdec_nn
  rw [hsqrt1] at hstep1
  rw [hsqrt2] at hstep2 hdec_nn
  have hstep2' :
      (K : ℝ) * rvMutInfo (Finset.Icc 1 N) (logW N)
          (fun n => (⟨n % M, Nat.mod_lt n hM_pos⟩ : Fin M)) (localBlock q L hq) ≤
        2 * (P : ℝ) +
        (K : ℝ) * ((L : ℝ) * (rvEnt (Finset.Icc 1 N) (logW N) (localBlock q L hq) / (L : ℝ))) -
        ((K : ℝ) * (L : ℝ)) *
          (rvEnt (Finset.Icc 1 N) (logW N) (localBlock q (K * L) hq) / ((K * L : ℕ) : ℝ)) +
        (K : ℝ) * (2 * ((M : ℝ) + cardY + (M : ℝ) * cardY) + 2 * cardY) *
          (err2 / Real.sqrt (logH N)) := by
    have he1 : (L : ℝ) * (rvEnt (Finset.Icc 1 N) (logW N) (localBlock q L hq) / (L : ℝ)) =
        rvEnt (Finset.Icc 1 N) (logW N) (localBlock q L hq) := mul_div_cancel₀ _ hLr_pos.ne'
    have he2 : ((K : ℝ) * (L : ℝ)) *
        (rvEnt (Finset.Icc 1 N) (logW N) (localBlock q (K * L) hq) / ((K * L : ℕ) : ℝ)) =
        rvEnt (Finset.Icc 1 N) (logW N) (localBlock q (K * L) hq) := by
      rw [← Nat.cast_mul]; exact mul_div_cancel₀ _ (by positivity)
    rw [he1, he2]
    exact hstep2
  exact real_scale_combine hcard_pos hKr_pos hLr_pos hP_pos.le (Nat.cast_nonneg _)
    (Real.sqrt_nonneg _) hsqrtH_pos hL_div_S hR2P hstep1 hstep2' hdec_nn hCerr_le

/-- Main AP-restricted logarithmically averaged two-point Chowla theorem (Tao 2016). -/
theorem tao2016_chowla_ap (q c h : ℕ) (hq : 1 ≤ q) (hh : 1 ≤ h) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |∑ n ∈ Finset.Icc 1 N, apCorr q c h n / (n : ℝ)| ≤ ε * logH N := by
  intro ε hε
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  let η : ℝ := (ε / 4) ^ 2 / 2
  have hη : 0 < η := by positivity
  obtain ⟨Pmin, hPmin16, hPcard⟩ := primeBand_card_lower q hq
  obtain ⟨Pf, hPf16, hPf⟩ := primeBand_log_avg q c h hq hh (ε / 4) (by positivity)
  let P0 : ℕ := max Pmin (max Pf 16)
  have hP0_16 : 16 ≤ P0 := le_trans (le_max_right _ _) (le_max_right _ _)
  let C1 : ℝ := 32 * (q.totient : ℝ) / η
  have hC1 : 0 < C1 := by positivity
  obtain ⟨A, hA1, hlog_scale⟩ := log_scaleP_le P0 hP0_16 C1 hC1
  -- Choose M so that ∑_{m < M} η / (32 * h * φ(q) * log(2 * P_m)) > log q + 2
  let c0 : ℝ := η / (32 * (h : ℝ) * (q.totient : ℝ))
  have hc0_pos : 0 < c0 := by positivity
  let target : ℝ := (Real.log (q : ℝ) + 2) * A / c0 + Real.log (Real.log 2) + 1
  let M : ℕ := Nat.ceil (Real.exp (Real.exp target)) + 2
  have hM_sum :
      Real.log (q : ℝ) + 2 <
        ∑ m ∈ Finset.range M,
          c0 / Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ) := by
    have h1 : Real.log (Real.log ((M + 2 : ℕ) : ℝ)) - Real.log (Real.log 2) ≤
        ∑ m ∈ Finset.range M, 1 / (((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ)) :=
      sum_inv_mul_log_ge M
    have hM_gt : Real.exp (Real.exp target) < ((M + 2 : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp (Real.exp target))
      have h2 : (Nat.ceil (Real.exp (Real.exp target)) : ℝ) < ((M + 2 : ℕ) : ℝ) := by
        dsimp [M]; push_cast; linarith
      linarith
    have hlogM : Real.exp target < Real.log ((M + 2 : ℕ) : ℝ) := by
      rw [← Real.log_exp (Real.exp target)]
      exact Real.log_lt_log (Real.exp_pos _) hM_gt
    have hloglogM : target < Real.log (Real.log ((M + 2 : ℕ) : ℝ)) := by
      rw [← Real.log_exp target]
      exact Real.log_lt_log (Real.exp_pos _) hlogM
    have hsum_term :
        (c0 / A) * ∑ m ∈ Finset.range M, 1 / (((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ)) ≤
          ∑ m ∈ Finset.range M, c0 / Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      have hPm16 : 16 ≤ scaleP P0 C1 m := le_trans hP0_16 (scaleP_ge P0 C1 m)
      have hlog_pos : 0 < Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * scaleP P0 C1 m))
      have hbound := hlog_scale m
      have heq : (c0 / A) * (1 / (((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ))) =
          c0 / (A * ((m + 2 : ℕ) : ℝ) * Real.log ((m + 2 : ℕ) : ℝ)) := by ring
      rw [heq]
      exact div_le_div_of_nonneg_left hc0_pos.le hlog_pos hbound
    have hmul : Real.log (q : ℝ) + 2 <
        (c0 / A) * (Real.log (Real.log ((M + 2 : ℕ) : ℝ)) - Real.log (Real.log 2)) := by
      have hdiff : (Real.log (q : ℝ) + 2) * A / c0 <
          Real.log (Real.log ((M + 2 : ℕ) : ℝ)) - Real.log (Real.log 2) := by
        dsimp [target] at hloglogM; linarith
      have h2 := mul_lt_mul_of_pos_left hdiff (by positivity : 0 < c0 / A)
      have heq : (c0 / A) * ((Real.log (q : ℝ) + 2) * A / c0) = Real.log (q : ℝ) + 2 := by
        field_simp [hc0_pos.ne', (by linarith : A ≠ 0)]
      linarith only [h2, heq]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c0 / A)
    linarith only [hmul, h3, hsum_term]
  -- For each m : Fin M, collect the three threshold N_0(m): Fourier, entropy decrement, Pinsker error
  have hper_scale : ∀ m : Fin M,
      ∃ Nm : ℕ, 3 ≤ Nm ∧ ∀ N : ℕ, Nm ≤ N →
        (primeBand q (scaleP P0 C1 m)).Nonempty ∧
        |(1 / ((primeBand q (scaleP P0 C1 m)).card : ℝ)) *
            ∑ p ∈ primeBand q (scaleP P0 C1 m),
              ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n| ≤ ε / 4 ∧
        (6 * (((2 * scaleP P0 C1 m : ℕ) : ℝ) ^ 2 + ((2 * scaleP P0 C1 m : ℕ) : ℝ) + 1)) /
            logH N ≤ ε / 4 ∧
        (1 / ((primeBand q (scaleP P0 C1 m)).card : ℝ)) *
            ∑ p : ↥(primeBand q (scaleP P0 C1 m)),
              rvMutInfo (Finset.Icc 1 N) (logW N)
                (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
                (localBlock q (4 * scaleP P0 C1 m * h) hq) ≤
          η / 4 +
          16 * (h : ℝ) * (q.totient : ℝ) * Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ) *
            (rvEnt (Finset.Icc 1 N) (logW N) (localBlock q (4 * scaleP P0 C1 m * h) hq) /
                ((4 * scaleP P0 C1 m * h : ℕ) : ℝ) -
              rvEnt (Finset.Icc 1 N) (logW N) (localBlock q (4 * scaleP P0 C1 (m.1 + 1) * h) hq) /
                ((4 * scaleP P0 C1 (m.1 + 1) * h : ℕ) : ℝ)) +
          η / 4 := by
    intro m
    set Pm := scaleP P0 C1 m
    set Km := scaleK P0 C1 m
    have hPm_ge : P0 ≤ Pm := scaleP_ge P0 C1 m
    have hPm_Pf : Pf ≤ Pm := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hPm_ge
    have hPm_Pmin : Pmin ≤ Pm := le_trans (le_max_left _ _) hPm_ge
    have hPm16 : 16 ≤ Pm := le_trans hP0_16 hPm_ge
    obtain ⟨hne, N_f, hNf3, hNf⟩ := hPf Pm hPm_Pf
    have hcard_lb : (Pm : ℝ) / (4 * (q.totient : ℝ) * Real.log ((2 * Pm : ℕ) : ℝ)) ≤
        ((primeBand q Pm).card : ℝ) := by
      have h1 := hPcard Pm hPm_Pmin
      have hlog_le : Real.log (Pm : ℝ) ≤ Real.log ((2 * Pm : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Pm)) (by exact_mod_cast (by omega : Pm ≤ 2 * Pm))
      have hlog_pos : 0 < Real.log (Pm : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < Pm))
      have h2 : (Pm : ℝ) / (4 * (q.totient : ℝ) * Real.log ((2 * Pm : ℕ) : ℝ)) ≤
          (Pm : ℝ) / (4 * (q.totient : ℝ) * Real.log (Pm : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      exact h2.trans h1
    obtain ⟨N_d, hNd3, hNd⟩ := scale_ent_decrement_eventual q h Pm Km hq hh
      (by have := scaleK_ge_two P0 C1 m; omega) hPm16 hcard_lb η hη
    let B_err : ℝ := 6 * (((2 * Pm : ℕ) : ℝ) ^ 2 + ((2 * Pm : ℕ) : ℝ) + 1)
    let N_e : ℕ := max 3 (Nat.ceil (Real.exp (4 * B_err / ε)) + 1)
    refine ⟨max N_f (max N_d N_e), le_trans hNf3 (le_max_left _ _), ?_⟩
    intro N hN
    have hN1 : 1 ≤ N := by omega
    have hHpos : 0 < logH N := logH_pos hN1
    refine ⟨hne, ?_, ?_, ?_⟩
    · have hf := hNf N (le_trans (le_max_left _ _) hN)
      have hharm_eq : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) = logH N := by
        unfold logH; refine Finset.sum_congr rfl fun n _ => one_div _
      have hrew :
          (1 / ((primeBand q Pm).card : ℝ)) *
              ∑ p ∈ primeBand q Pm, ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n =
            ((1 / ((primeBand q Pm).card : ℝ)) *
              ∑ p ∈ primeBand q Pm, ∑ n ∈ Finset.Icc 1 N,
                (if n % q = c % q then lamR n else 0) * lamR (n + p * h) / (n : ℝ)) / logH N := by
        rw [mul_div_assoc, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold logW apCorr
        ring
      rw [hrew, abs_div, abs_of_pos hHpos, div_le_iff₀ hHpos, ← hharm_eq]
      exact hf
    · have hNe : N_e ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
      have hNgt : Real.exp (4 * B_err / ε) ≤ (N : ℝ) := by
        have h1 : Nat.ceil (Real.exp (4 * B_err / ε)) ≤ N := by dsimp [N_e] at hNe; omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hlog_ge : 4 * B_err / ε ≤ logH N := by
        have h1 : 4 * B_err / ε ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le (by positivity)).mpr hNgt
        exact h1.trans (logH_ge_log hN1)
      rw [div_le_iff₀ hHpos]
      have h1 := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ ε / 4)
      have h2 : ε / 4 * (4 * B_err / ε) = B_err := by field_simp [hε.ne']
      linarith only [h1, h2]
    · have hd := hNd N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
      have hKm_ge : C1 * Real.log ((2 * Pm : ℕ) : ℝ) ≤ (Km : ℝ) := by
        have hceil := Nat.le_ceil (C1 * Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ))
        dsimp only [Km, Pm, scaleK]
        rw [Nat.cast_add, Nat.cast_ofNat]
        linarith
      have hKm_pos : (0 : ℝ) < (Km : ℝ) := by
        exact_mod_cast (by have := scaleK_ge_two P0 C1 m; omega : 0 < Km)
      have hterm1 :
          (8 * (q.totient : ℝ) * Real.log ((2 * Pm : ℕ) : ℝ)) / (Km : ℝ) ≤ η / 4 := by
        rw [div_le_iff₀ hKm_pos]
        have h1 := mul_le_mul_of_nonneg_left hKm_ge (by positivity : 0 ≤ η / 4)
        have h2 : η / 4 * (C1 * Real.log ((2 * Pm : ℕ) : ℝ)) =
            8 * (q.totient : ℝ) * Real.log ((2 * Pm : ℕ) : ℝ) := by
          dsimp [C1]; field_simp [hη.ne']; ring
        linarith only [h1, h2]
      have hL_succ : Km * (4 * Pm * h) = 4 * scaleP P0 C1 (m.1 + 1) * h := by
        rw [scaleP_succ]; ring
      rw [hL_succ] at hd
      linarith only [hd, hterm1]
  choose Nfun hNfun3 hNfun using hper_scale
  let N₀ : ℕ := max 3 (Finset.univ.sup Nfun)
  refine ⟨N₀, le_max_left _ _, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  have hHpos : 0 < logH N := logH_pos hN1
  have hw : ∀ n ∈ Finset.Icc 1 N, 0 ≤ logW N n := fun n _ => logW_nonneg N n hN1
  have hsumW : ∑ n ∈ Finset.Icc 1 N, logW N n = 1 := sum_logW hN1
  -- Pigeonhole over m : Fin M to find a scale with small entropy decrement
  let hEnt : ℕ → ℝ := fun m =>
    rvEnt (Finset.Icc 1 N) (logW N) (localBlock q (4 * scaleP P0 C1 m * h) hq) /
      ((4 * scaleP P0 C1 m * h : ℕ) : ℝ)
  have hex_good : ∃ m : Fin M,
      16 * (h : ℝ) * (q.totient : ℝ) * Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ) *
          (hEnt m.1 - hEnt (m.1 + 1)) ≤ η / 2 := by
    by_contra hall
    push Not at hall
    have hstep_gt : ∀ m ∈ Finset.range M,
        c0 / Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ) < hEnt m - hEnt (m + 1) := by
      intro m hm
      have hgt := hall ⟨m, Finset.mem_range.mp hm⟩
      have hPm16 : 16 ≤ scaleP P0 C1 m := le_trans hP0_16 (scaleP_ge P0 C1 m)
      have hlog_pos : 0 < Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * scaleP P0 C1 m))
      have hcoeff_pos : 0 < 16 * (h : ℝ) * (q.totient : ℝ) * Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ) := by
        positivity
      rw [div_lt_iff₀ hlog_pos]
      have hmul := mul_lt_mul_of_pos_left hgt (by positivity : 0 < 1 / (16 * (h : ℝ) * (q.totient : ℝ)))
      have heq1 : (1 / (16 * (h : ℝ) * (q.totient : ℝ))) * (η / 2) = c0 := by
        dsimp [c0]; field_simp [(by positivity : (h : ℝ) ≠ 0), hφ_pos.ne']; ring
      have heq2 : (1 / (16 * (h : ℝ) * (q.totient : ℝ))) *
          (16 * (h : ℝ) * (q.totient : ℝ) * Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ) *
            (hEnt m - hEnt (m + 1))) =
          (hEnt m - hEnt (m + 1)) * Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ) := by
        field_simp [(by positivity : (h : ℝ) ≠ 0), hφ_pos.ne']
      linarith only [hmul, heq1, heq2]
    have htele : ∑ m ∈ Finset.range M, (hEnt m - hEnt (m + 1)) = hEnt 0 - hEnt M := by
      clear hstep_gt hall
      induction M with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_gt :
        ∑ m ∈ Finset.range M, c0 / Real.log ((2 * scaleP P0 C1 m : ℕ) : ℝ) ≤ hEnt 0 - hEnt M := by
      rw [← htele]
      exact Finset.sum_le_sum fun m hm => (hstep_gt m hm).le
    have h0_le : hEnt 0 ≤ Real.log (q : ℝ) + 1 := by
      dsimp [hEnt]
      have hL0 : 1 ≤ 4 * scaleP P0 C1 0 * h := by
        change 1 ≤ 4 * P0 * h; nlinarith
      have hL0r : (1 : ℝ) ≤ ((4 * scaleP P0 C1 0 * h : ℕ) : ℝ) := by exact_mod_cast hL0
      have hle := rvEnt_localBlock_le q (4 * scaleP P0 C1 0 * h) hq (Finset.Icc 1 N) (logW N) hw hsumW
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [hle, hL0r, hlogq_nn, hlog2_le1]
    have hM_nn : 0 ≤ hEnt M := by
      dsimp [hEnt]
      exact div_nonneg (rvEnt_nonneg _ _ hw hsumW _) (by positivity)
    linarith only [hM_sum, hsum_gt, h0_le, hM_nn]
  -- Evaluate at the good scale m
  obtain ⟨m, hm_good⟩ := hex_good
  have hNm : Nfun m ≤ N :=
    le_trans (Finset.le_sup (f := Nfun) (Finset.mem_univ m)) (le_trans (le_max_right _ _) hN)
  obtain ⟨hne, hf_bound, herr_bound, hdec_bound⟩ := hNfun m N hNm
  set Pm := scaleP P0 C1 m
  set S := primeBand q Pm
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hne.card_pos
  have hMI_avg :
      (1 / (S.card : ℝ)) *
          ∑ p : ↥S,
            rvMutInfo (Finset.Icc 1 N) (logW N)
              (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
              (localBlock q (4 * Pm * h) hq) ≤ η := by
    dsimp [hEnt] at hm_good
    linarith only [hdec_bound, hm_good]
  -- Average single_prime_pinsker_decouple over p ∈ S
  have havg_pinsker :
      |∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n| ≤
        |(1 / (S.card : ℝ)) *
            ∑ p ∈ S, ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n| +
        (1 / (S.card : ℝ)) *
            ∑ p : ↥S, Real.sqrt (2 * rvMutInfo (Finset.Icc 1 N) (logW N)
              (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
              (localBlock q (4 * Pm * h) hq)) +
        (6 * (((2 * Pm : ℕ) : ℝ) ^ 2 + ((2 * Pm : ℕ) : ℝ) + 1)) / logH N := by
    have hconst :
        ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n =
          (1 / (S.card : ℝ)) * ∑ _p ∈ S, ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hS_pos.ne', one_mul]
    have hdiff :
        |∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n -
          (1 / (S.card : ℝ)) *
            ∑ p ∈ S, ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n| ≤
        (1 / (S.card : ℝ)) *
            ∑ p : ↥S, Real.sqrt (2 * rvMutInfo (Finset.Icc 1 N) (logW N)
              (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
              (localBlock q (4 * Pm * h) hq)) +
        (6 * (((2 * Pm : ℕ) : ℝ) ^ 2 + ((2 * Pm : ℕ) : ℝ) + 1)) / logH N := by
      conv_lhs => rw [hconst]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / (S.card : ℝ))]
      have hsum_attach :
          ∑ p ∈ S, (∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n -
              ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n) =
            ∑ p : ↥S, (∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n -
              ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p.1 * h) n) := by
        rw [Finset.univ_eq_attach, Finset.sum_attach S (fun p =>
          ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n -
            ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n)]
      rw [hsum_attach]
      have hPm1 : 1 ≤ Pm := by have := le_trans hP0_16 (scaleP_ge P0 C1 m); omega
      calc
        (1 / (S.card : ℝ)) *
            |∑ p : ↥S, (∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n -
              ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p.1 * h) n)|
          ≤ (1 / (S.card : ℝ)) *
              ∑ p : ↥S, |∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n -
                ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p.1 * h) n| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (one_div_nonneg.mpr (Nat.cast_nonneg _))
        _ ≤ (1 / (S.card : ℝ)) *
              ∑ p : ↥S, (Real.sqrt (2 * rvMutInfo (Finset.Icc 1 N) (logW N)
                (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
                (localBlock q (4 * Pm * h) hq)) +
                (6 * (((2 * Pm : ℕ) : ℝ) ^ 2 + ((2 * Pm : ℕ) : ℝ) + 1)) / logH N) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_)
              (one_div_nonneg.mpr (Nat.cast_nonneg _))
            have hsp := single_prime_pinsker_decouple (c := c) (P := Pm) (p := p.1)
              hq hh hPm1 hN1 p.2
            have hp2P : (p.1 : ℝ) ≤ ((2 * Pm : ℕ) : ℝ) := by
              exact_mod_cast (mem_primeBand.mp p.2).2.1
            have hle : (6 * ((p.1 : ℝ) ^ 2 + (p.1 : ℝ) + 1)) / logH N ≤
                (6 * (((2 * Pm : ℕ) : ℝ) ^ 2 + ((2 * Pm : ℕ) : ℝ) + 1)) / logH N := by
              refine div_le_div_of_nonneg_right ?_ hHpos.le
              have hp_nn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
              nlinarith only [hp2P, hp_nn]
            linarith only [hsp, hle]
        _ = (1 / (S.card : ℝ)) *
              ∑ p : ↥S, Real.sqrt (2 * rvMutInfo (Finset.Icc 1 N) (logW N)
                (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
                (localBlock q (4 * Pm * h) hq)) +
            (6 * (((2 * Pm : ℕ) : ℝ) ^ 2 + ((2 * Pm : ℕ) : ℝ) + 1)) / logH N := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
              nsmul_eq_mul, mul_add, ← mul_assoc, one_div_mul_cancel hS_pos.ne', one_mul]
    have htri := abs_sub_abs_le_abs_sub
      (∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n)
      ((1 / (S.card : ℝ)) * ∑ p ∈ S, ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c (p * h) n)
    linarith only [htri, hdiff]
  -- Cauchy-Schwarz on the average of square roots: (1/|S| ∑ √(2 I_p)) ≤ √(2 η) = ε / 4
  have hsqrt_avg :
      (1 / (S.card : ℝ)) *
          ∑ p : ↥S, Real.sqrt (2 * rvMutInfo (Finset.Icc 1 N) (logW N)
            (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
            (localBlock q (4 * Pm * h) hq)) ≤ ε / 4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ↥S)
      (fun _ => (1 : ℝ))
      (fun p => Real.sqrt (2 * rvMutInfo (Finset.Icc 1 N) (logW N)
        (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
        (localBlock q (4 * Pm * h) hq)))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, mul_one] at hcs
    have hsq_sum :
        ∑ p : ↥S, (Real.sqrt (2 * rvMutInfo (Finset.Icc 1 N) (logW N)
            (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
            (localBlock q (4 * Pm * h) hq))) ^ 2 =
          2 * ∑ p : ↥S, rvMutInfo (Finset.Icc 1 N) (logW N)
            (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
            (localBlock q (4 * Pm * h) hq) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hnn := rvMutInfo_nonneg (Finset.Icc 1 N) (logW N) hw hsumW
        (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
        (localBlock q (4 * Pm * h) hq)
      exact Real.sq_sqrt (by linarith)
    rw [hsq_sum] at hcs
    have hsq_le :
        ((1 / (S.card : ℝ)) *
          ∑ p : ↥S, Real.sqrt (2 * rvMutInfo (Finset.Icc 1 N) (logW N)
            (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
            (localBlock q (4 * Pm * h) hq))) ^ 2 ≤ (ε / 4) ^ 2 := by
      rw [mul_pow]
      have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg (1 / (S.card : ℝ)))
      have h2 : (1 / (S.card : ℝ)) ^ 2 * ((S.card : ℝ) *
          (2 * ∑ p : ↥S, rvMutInfo (Finset.Icc 1 N) (logW N)
            (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
            (localBlock q (4 * Pm * h) hq))) =
          2 * ((1 / (S.card : ℝ)) * ∑ p : ↥S, rvMutInfo (Finset.Icc 1 N) (logW N)
            (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
            (localBlock q (4 * Pm * h) hq)) := by
        field_simp [hS_pos.ne']
      have h3 : 2 * η = (ε / 4) ^ 2 := by dsimp [η]; ring
      linarith only [h1, h2, hMI_avg, h3]
    have hnn_lhs : 0 ≤ (1 / (S.card : ℝ)) *
        ∑ p : ↥S, Real.sqrt (2 * rvMutInfo (Finset.Icc 1 N) (logW N)
          (fun n => (⟨n % p.1, Nat.mod_lt n (mem_primeBand.mp p.2).2.2.1.pos⟩ : Fin p.1))
          (localBlock q (4 * Pm * h) hq)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    nlinarith only [hsq_le, hnn_lhs, hε]
  -- Finish by multiplying |∑ logW N n * apCorr| ≤ 3ε/4 ≤ ε by logH N
  have hlogW_bound : |∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n| ≤ ε := by
    linarith only [havg_pinsker, hf_bound, hsqrt_avg, herr_bound, hε]
  have hrew :
      ∑ n ∈ Finset.Icc 1 N, logW N n * apCorr q c h n =
        (∑ n ∈ Finset.Icc 1 N, apCorr q c h n / (n : ℝ)) / logH N := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold logW
    ring
  rw [hrew, abs_div, abs_of_pos hHpos, div_le_iff₀ hHpos] at hlogW_bound
  exact hlogW_bound

end

end Tao2016Chowla
