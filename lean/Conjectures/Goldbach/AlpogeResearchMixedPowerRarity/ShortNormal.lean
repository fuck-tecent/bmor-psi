import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.ShortNormalBound
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear

/- ShortIntegral -/
section

/-! Integrality of scaled minors of the normalized differential matrix
`forms n a b Z`. Using Bézout's identity for each coprime pair `(a i, b i)`,
every column of `6 • (forms n a b Z).submatrix id J` is an integral linear
combination of the common differential column and the original columns of `Z`.
Expanding via `det_expand` leaves at most one common differential column per
nonzero minor, whose `6 * n` denominator clears against `6 * n * D`. -/
namespace MixPow.Short

private lemma exists_bezout_six {x y : ℕ} (hcop : x.Coprime y) :
    ∃ u v : ℤ, 3 * u * (y : ℤ) ^ 2 - 2 * v * (x : ℤ) = 6 := by
  have hc : (y ^ 2).Coprime x := (hcop.pow_right 2).symm
  have hgcd : (Nat.gcd (y ^ 2) x : ℤ) = 1 := by exact_mod_cast hc.gcd_eq_one
  have hbez := Nat.gcd_eq_gcd_ab (y ^ 2) x
  rw [hgcd] at hbez
  refine ⟨2 * Nat.gcdA (y ^ 2) x, -3 * Nat.gcdB (y ^ 2) x, ?_⟩
  push_cast at hbez
  linarith

private lemma six_mul_form_some {ι : Type} {n : ℕ} {a b : Slot → ℕ} {Z : Matrix ι Col ℚ}
    (h : Rep n a b) (hn : 1 ≤ n)
    (ht : ∀ k i j, dn a b Z k i = dn a b Z k j)
    (s : Slot) {u v : ℤ} (huv : 3 * u * (b s : ℤ) ^ 2 - 2 * v * (a s : ℤ) = 6)
    (k : ι) :
    6 * forms n a b Z k (some s) =
      (-(3 * u * (a s : ℤ) + 2 * v * (b s : ℤ)) : ℤ) * forms n a b Z k none +
        (u : ℚ) * Z k (.inl s) + (v : ℚ) * Z k (.inr s) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heqn : (a s : ℚ) ^ 2 + (b s : ℚ) ^ 3 = (n : ℚ) := by
    exact_mod_cast h.eqn s
  have huvq : 3 * (u : ℚ) * (b s : ℚ) ^ 2 - 2 * (v : ℚ) * (a s : ℚ) = 6 := by
    exact_mod_cast huv
  simp only [forms, Matrix.of_apply]
  rw [ht k 0 s]
  simp only [dn]
  push_cast
  field_simp [hn0]
  rw [← heqn]
  linear_combination -(2 * (b s : ℚ) * Z k (.inl s) - 3 * (a s : ℚ) * Z k (.inr s)) * huvq

private def aug {ι : Type} (n : ℕ) (a b : Slot → ℕ) (Z : Matrix ι Col ℚ) :
    Matrix ι (Option Col) ℚ :=
  Matrix.of fun k j => match j with
    | none => forms n a b Z k none
    | some c => Z k c

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {a b : Slot → ℕ}
  {Z : Matrix ι Col ℚ} {D : ℤ} {Δ : (ι → Col) → ℤ}

private lemma aug_minor_integral (hn : 1 ≤ n) (hD : D ≠ 0)
    (hd : ∀ K, (Z.submatrix id K).det = (Δ K : ℚ) / D)
    (K : ι → Option Col) :
    ∃ e : ℤ, (e : ℚ) = (6 * (n : ℚ) * D) * ((aug n a b Z).submatrix id K).det := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  by_cases h0 : ∃ i₀ : ι, K i₀ = none
  · rcases h0 with ⟨i₀, hi₀⟩
    by_cases h1 : ∃ i₁ : ι, i₁ ≠ i₀ ∧ K i₁ = none
    · rcases h1 with ⟨i₁, hne, hi₁⟩
      have hdet : ((aug n a b Z).submatrix id K).det = 0 := by
        apply Matrix.det_zero_of_column_eq hne
        intro k
        simp [hi₀, hi₁]
      exact ⟨0, by simp [hdet]⟩
    · have hother : ∀ i : ι, i ≠ i₀ → K i ≠ none := by
        intro i hne hi
        exact h1 ⟨i, hne, hi⟩
      let M : Matrix ι ι ℚ := (aug n a b Z).submatrix id K
      let va : ι → ℚ := fun k => Z k (.inl 0)
      let vb : ι → ℚ := fun k => Z k (.inr 0)
      have hcol : (6 * (n : ℚ)) • (fun k => M k i₀) =
          (2 * (a 0 : ℚ)) • va + (3 * (b 0 : ℚ) ^ 2) • vb := by
        funext k
        simp only [M, aug, Matrix.submatrix_apply, id_eq, Matrix.of_apply, hi₀, forms, dn,
          va, vb, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hn0]
      have hself : M.updateCol i₀ (fun k => M k i₀) = M := by
        ext k i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [Matrix.updateCol_ne hi]
      let Kcol : Col → ι → Col := fun c i =>
        if hi : i = i₀ then c else (K i).get (Option.isSome_iff_ne_none.mpr (hother i hi))
      have hupd : ∀ c : Col, M.updateCol i₀ (fun k => Z k c) = Z.submatrix id (Kcol c) := by
        intro c
        ext k i
        by_cases hi : i = i₀
        · subst hi; simp [Kcol]
        · have hKi : K i = some (Kcol c i) := by
            simp [Kcol, hi]
          simp [Matrix.updateCol_ne hi, M, aug, hKi]
      have hdet : (6 * (n : ℚ)) * M.det =
          2 * (a 0 : ℚ) * ((Δ (Kcol (.inl 0)) : ℚ) / D) +
            3 * (b 0 : ℚ) ^ 2 * ((Δ (Kcol (.inr 0)) : ℚ) / D) := by
        calc (6 * (n : ℚ)) * M.det
            = (6 * (n : ℚ)) * (M.updateCol i₀ (fun k => M k i₀)).det := by rw [hself]
          _ = (M.updateCol i₀ ((6 * (n : ℚ)) • (fun k => M k i₀))).det := by
                rw [Matrix.det_updateCol_smul]
          _ = (M.updateCol i₀ ((2 * (a 0 : ℚ)) • va + (3 * (b 0 : ℚ) ^ 2) • vb)).det := by
                rw [hcol]
          _ = (M.updateCol i₀ ((2 * (a 0 : ℚ)) • va)).det +
                (M.updateCol i₀ ((3 * (b 0 : ℚ) ^ 2) • vb)).det := by
                rw [Matrix.det_updateCol_add]
          _ = 2 * (a 0 : ℚ) * (M.updateCol i₀ va).det +
                3 * (b 0 : ℚ) ^ 2 * (M.updateCol i₀ vb).det := by
                rw [Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
          _ = 2 * (a 0 : ℚ) * (Z.submatrix id (Kcol (.inl 0))).det +
                3 * (b 0 : ℚ) ^ 2 * (Z.submatrix id (Kcol (.inr 0))).det := by
                rw [hupd (.inl 0), hupd (.inr 0)]
          _ = 2 * (a 0 : ℚ) * ((Δ (Kcol (.inl 0)) : ℚ) / D) +
                3 * (b 0 : ℚ) ^ 2 * ((Δ (Kcol (.inr 0)) : ℚ) / D) := by
                rw [hd, hd]
      refine ⟨2 * (a 0 : ℤ) * Δ (Kcol (.inl 0)) + 3 * (b 0 : ℤ) ^ 2 * Δ (Kcol (.inr 0)), ?_⟩
      have hmul : (6 * (n : ℚ) * D) * M.det = (D : ℚ) * ((6 * (n : ℚ)) * M.det) := by ring
      rw [hmul, hdet]
      push_cast
      field_simp [hDq]
  · have hnone : ∀ i : ι, K i ≠ none := by
      intro i hi
      exact h0 ⟨i, hi⟩
    let K' : ι → Col := fun i => (K i).get (Option.isSome_iff_ne_none.mpr (hnone i))
    have hK : ∀ i : ι, K i = some (K' i) := fun i => (Option.some_get _).symm
    have heq : (aug n a b Z).submatrix id K = Z.submatrix id K' := by
      ext k i
      simp [aug, hK i]
    refine ⟨6 * (n : ℤ) * Δ K', ?_⟩
    rw [heq, hd K']
    push_cast
    field_simp [hDq]

theorem integral_minor (h : Rep n a b) (hn : 1 ≤ n) (hD : D ≠ 0)
    (hd : ∀ J, (Z.submatrix id J).det = (Δ J : ℚ) / D)
    (ht : ∀ k i j, dn a b Z k i = dn a b Z k j)
    (J : ι → Option Slot) :
    ∃ e : ℤ, (e:ℚ) = (6 * (n:ℚ) * 6^Fintype.card ι * D) *
      ((forms n a b Z).submatrix id J).det := by
  choose u v huv using fun s : Slot => exists_bezout_six (h.cop s)
  let c : ι → Option Col → ℤ := fun i o =>
    match J i with
    | none => if o = none then 6 else 0
    | some s =>
        if o = none then -(3 * u s * (a s : ℤ) + 2 * v s * (b s : ℤ))
        else if o = some (.inl s) then u s
        else if o = some (.inr s) then v s
        else 0
  let W : Matrix ι ι ℚ := (6 : ℚ) • ((forms n a b Z).submatrix id J)
  have he : ∀ i k, W k i = ∑ o : Option Col, (c i o : ℚ) * aug n a b Z k o := by
    intro i k
    cases hJi : J i with
    | none =>
        simp [W, c, hJi, aug]
    | some s =>
        have hsum :
            ∑ o : Option Col, (c i o : ℚ) * aug n a b Z k o =
              (-(3 * u s * (a s : ℤ) + 2 * v s * (b s : ℤ)) : ℤ) * forms n a b Z k none +
                (u s : ℚ) * Z k (.inl s) + (v s : ℚ) * Z k (.inr s) := by
          rw [Fintype.sum_option, Fintype.sum_sum_type]
          simp [c, hJi, aug, add_assoc]
        rw [hsum]
        simpa [W, hJi] using six_mul_form_some h hn ht s (huv s) k
  have hexp : W.det =
      ∑ K : ι → Option Col, (∏ i, (c i (K i) : ℚ)) * ((aug n a b Z).submatrix id K).det :=
    det_expand (aug n a b Z) W (fun i o => (c i o : ℚ)) he
  choose e he_eq using fun K : ι → Option Col => aug_minor_integral hn hD hd K
  refine ⟨∑ K : ι → Option Col, (∏ i, c i (K i)) * e K, ?_⟩
  have hWdet : W.det = 6 ^ Fintype.card ι * ((forms n a b Z).submatrix id J).det :=
    Matrix.det_smul ((forms n a b Z).submatrix id J) (6 : ℚ)
  calc
    ((∑ K : ι → Option Col, (∏ i, c i (K i)) * e K : ℤ) : ℚ)
        = ∑ K : ι → Option Col, (∏ i, (c i (K i) : ℚ)) * (e K : ℚ) := by
            push_cast
            rfl
    _ = ∑ K : ι → Option Col,
          (∏ i, (c i (K i) : ℚ)) * ((6 * (n : ℚ) * D) * ((aug n a b Z).submatrix id K).det) := by
            refine Finset.sum_congr rfl fun K _ => ?_
            rw [he_eq K]
    _ = (6 * (n : ℚ) * D) *
          ∑ K : ι → Option Col, (∏ i, (c i (K i) : ℚ)) * ((aug n a b Z).submatrix id K).det := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun K _ => by ring
    _ = (6 * (n : ℚ) * D) * W.det := by rw [hexp]
    _ = (6 * (n : ℚ) * 6 ^ Fintype.card ι * D) * ((forms n a b Z).submatrix id J).det := by
            rw [hWdet]
            ring

end MixPow.Short

end

/- ShortPigeon -/
section

/-! Finite pigeonhole lemma for short normal extraction (following g168 section 4.2). -/
namespace MixPow.Short

theorem pigeonhole {T : ℝ} (hT : 1 ≤ T) (v : Slot → ℤ)
    (hv : ∀ i, |(v i:ℝ)| < T^2) :
    ∃ u : Slot → ℤ, u ≠ 0 ∧ (∀ i, |u i| ≤ (⌈3*T⌉₊:ℤ)) ∧ ∑ i, u i*v i = 0 := by
  let H : ℕ := ⌈3 * T⌉₊
  have hHT : 3 * T ≤ (H : ℝ) := Nat.le_ceil (3 * T)
  have hH1 : 1 ≤ H := by
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (H : ℝ))
  let K : ℕ := H ^ 3
  let M : ℕ := K / 3
  let f : (Slot → Fin (H + 1)) → ℤ := fun w => ∑ i : Slot, ((w i : ℕ) : ℤ) * v i
  let t : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hmaps : ∀ w ∈ (Finset.univ : Finset (Slot → Fin (H + 1))), f w ∈ t := by
    intro w _
    have hcast : (f w : ℝ) = ∑ i : Slot, ((w i : ℕ) : ℝ) * (v i : ℝ) := by
      simp [f]
    have hterm : ∀ i : Slot, |((w i : ℕ) : ℝ) * (v i : ℝ)| ≤ (H : ℝ) * T ^ 2 := by
      intro i
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (w i : ℕ))]
      have hw_le : ((w i : ℕ) : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (w i).isLt
      exact mul_le_mul hw_le (le_of_lt (hv i)) (abs_nonneg _) (Nat.cast_nonneg H)
    have hsum : |(f w : ℝ)| ≤ 3 * ((H : ℝ) * T ^ 2) := by
      rw [hcast]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
      simp
    have hsq : (3 * T) ^ 2 ≤ (H : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hHT 2
    have h3 : 3 * |(f w : ℝ)| ≤ (K : ℝ) := by
      calc 3 * |(f w : ℝ)|
          ≤ 3 * (3 * ((H : ℝ) * T ^ 2)) := by linarith
        _ = (H : ℝ) * (3 * T) ^ 2 := by ring
        _ ≤ (H : ℝ) * (H : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg H)
        _ = (K : ℝ) := by simp [K]; ring
    have hup : 3 * f w ≤ (K : ℤ) := by
      exact_mod_cast (by linarith [le_abs_self (f w : ℝ)] : (3 * f w : ℝ) ≤ (K : ℝ))
    have hdn : -(K : ℤ) ≤ 3 * f w := by
      exact_mod_cast (by linarith [neg_le_abs (f w : ℝ)] : -(K : ℝ) ≤ (3 * f w : ℝ))
    refine Finset.mem_Icc.mpr ?_
    dsimp only [M]
    omega
  have hcard : t.card < (Finset.univ : Finset (Slot → Fin (H + 1))).card := by
    have ht_card : t.card = 2 * M + 1 := by
      simp [t]
      omega
    have hs_card : (Finset.univ : Finset (Slot → Fin (H + 1))).card = (H + 1) ^ 3 := by
      simp
    have hexp : (H + 1) ^ 3 = K + 3 * H ^ 2 + 3 * H + 1 := by
      dsimp only [K]
      ring
    rw [ht_card, hs_card, hexp]
    dsimp only [M]
    omega
  obtain ⟨w₁, _, w₂, _, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨fun i => ((w₁ i : ℕ) : ℤ) - ((w₂ i : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro hu
    apply hne
    funext i
    have hi : ((w₁ i : ℕ) : ℤ) - ((w₂ i : ℕ) : ℤ) = 0 := congrFun hu i
    exact Fin.ext (by omega)
  · intro i
    dsimp only
    have hw₁ : (w₁ i : ℕ) < H + 1 := (w₁ i).isLt
    have hw₂ : (w₂ i : ℕ) < H + 1 := (w₂ i).isLt
    exact abs_le.mpr ⟨by omega, by omega⟩
  · have hsub :
        (∑ i : Slot, (((w₁ i : ℕ) : ℤ) - ((w₂ i : ℕ) : ℤ)) * v i) = f w₁ - f w₂ := by
      simp only [f, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, hfeq, sub_self]

end MixPow.Short

end

/- ShortPlucker -/
section

/-! Short relations for three elliptic columns, following the mixed-power
construction of g168, §4.2. A maximal choice of elliptic columns makes
the Cramer numerators for all common differential slots vanish. -/

namespace MixPow.Short

open Finset

variable {ι : Type} [Fintype ι]

private def picks (J : ι → Option Slot) : Finset ι :=
  univ.filter fun p => J p ≠ none

variable [DecidableEq ι]

private theorem picks_update (J : ι → Option Slot) (p : ι) (i : Slot) :
    picks (Function.update J p (some i)) = insert p (picks J) := by
  ext j
  by_cases hj : j = p <;> simp [picks, hj, Function.update_of_ne]

private theorem expand_col (C : Matrix ι (Option Slot) ℚ) (d : ℚ) (J : ι → Option Slot)
    (e : (ι → Option Slot) → ℤ)
    (he : ∀ G, (e G : ℚ) = d * (C.submatrix id G).det)
    (hz : ∀ p, p ∉ picks J → ∀ i, e (Function.update J p (some i)) = 0)
    (i : Slot) (k : ι) :
    (e J : ℚ) * C k (some i) =
      ∑ p ∈ picks J, C k (J p) * (e (Function.update J p (some i)) : ℚ) := by
  have hu (p : ι) :
      C.submatrix id (Function.update J p (some i)) =
        (C.submatrix id J).updateCol p (fun r => C r (some i)) := by
    ext r j
    by_cases hj : j = p <;> simp [hj, Function.update_of_ne]
  have h := congrFun (Matrix.mulVec_cramer (C.submatrix id J) (fun r => C r (some i))) k
  change (∑ p, C k (J p) * Matrix.cramer (C.submatrix id J) (fun r => C r (some i)) p) =
    (C.submatrix id J).det * C k (some i) at h
  calc
    _ = ∑ p, C k (J p) * (e (Function.update J p (some i)) : ℚ) := by
      rw [he, mul_assoc, ← h, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [he, hu, Matrix.cramer_apply]
      ring
    _ = _ := by
      symm
      refine sum_subset (subset_univ _) fun p _ hp => ?_
      simp [hz p hp i]

private def spike (a : Slot) (z : ℤ) (i : Slot) : ℤ := if i = a then z else 0

private theorem spike_sum (a : Slot) (z : ℤ) (v : Slot → ℚ) :
    ∑ i, (spike a z i : ℚ) * v i = z * v a := by
  simp [spike, ite_mul]

private theorem spike_bound {T : ℝ} (a i : Slot) {z : ℤ} (hz : |(z : ℝ)| < T) :
    |(spike a z i : ℝ)| ≤ T := by
  unfold spike
  split
  · exact hz.le
  · simpa using (abs_nonneg _).trans hz.le

omit [Fintype ι] [DecidableEq ι] in
private theorem two_cols {T : ℝ} (a b : Slot) (t : ℤ)
    (P Q : Slot → ℤ) (B : ι → Slot → ℚ)
    (ht : t ≠ 0) (ht' : |(t : ℝ)| < T)
    (hp : ∀ i, |(P i : ℝ)| < T) (hq : ∀ i, |(Q i : ℝ)| < T)
    (heq : ∀ i k, (t : ℚ) * B k i = B k a * (P i : ℚ) + B k b * (Q i : ℚ)) :
    ∃ u : Slot → ℤ, u ≠ 0 ∧ (∀ i, |u i| ≤ (⌈3 * T⌉₊ : ℤ)) ∧
      ∀ k, ∑ i, (u i : ℚ) * B k i = 0 := by
  obtain ⟨c, hca, hcb⟩ :=
    (show ∀ a b : Slot, ∃ c : Slot, c ≠ a ∧ c ≠ b by decide) a b
  let u : Slot → ℤ := fun i => spike c t i - spike a (P c) i - spike b (Q c) i
  refine ⟨u, ?_, ?_, ?_⟩
  · intro hu
    exact ht (by simpa [u, spike, hca, hcb] using congrFun hu c)
  · intro i
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_abs, Int.cast_natCast]
    apply le_trans _ (Nat.le_ceil _)
    simp only [u, Int.cast_sub]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    linarith only [spike_bound c i ht', spike_bound a i (hp c), spike_bound b i (hq c)]
  · intro k
    simp only [u, Int.cast_sub, sub_mul, sum_sub_distrib, spike_sum]
    linarith only [heq c k]

/-- A common scaling giving integral minors yields a simultaneous
short integral relation on the three elliptic columns. -/
theorem plucker {C : Matrix ι (Option Slot) ℚ} {d : ℚ} {T : ℝ}
    (hT : 1 ≤ T) (hd : d ≠ 0)
    (hne : ∃ J : ι → Option Slot, (C.submatrix id J).det ≠ 0)
    (h : ∀ J : ι → Option Slot, ∃ e : ℤ, (e : ℚ) = d * (C.submatrix id J).det ∧
      |(e : ℝ)| < T ^ (3 - cnt J)) :
    ∃ u : Slot → ℤ, u ≠ 0 ∧ (∀ i, |u i| ≤ (⌈3 * T⌉₊ : ℤ)) ∧
      ∀ k, ∑ i, (u i : ℚ) * C k (some i) = 0 := by
  classical
  choose e he hb using h
  let W := univ.filter fun J : ι → Option Slot => (C.submatrix id J).det ≠ 0
  have hw : W.Nonempty := by
    obtain ⟨J, hJ⟩ := hne
    exact ⟨J, mem_filter.mpr ⟨mem_univ _, hJ⟩⟩
  obtain ⟨J, hJ, hmax⟩ := W.exists_max_image cnt hw
  have htq : (e J : ℚ) ≠ 0 := by
    rw [he]
    exact mul_ne_zero hd (mem_filter.mp hJ).2
  have ht : e J ≠ 0 := by exact_mod_cast htq
  -- Three elliptic columns would force a nonzero integer of magnitude below one.
  have hsmall : cnt J ≤ 2 := by
    by_contra! hlarge
    have hone : (1 : ℝ) ≤ |(e J : ℝ)| := by exact_mod_cast Int.one_le_abs ht
    have hlt := hb J
    rw [show 3 - cnt J = 0 by omega, pow_zero] at hlt
    exact (not_lt.mpr hone) hlt
  let P (p : ι) (i : Slot) := e (Function.update J p (some i))
  have hP (p : ι) (hp : p ∈ picks J) (i : Slot) : |(P p i : ℝ)| < T ^ (3 - cnt J) := by
    have hcnt : cnt (Function.update J p (some i)) = cnt J := by
      change (picks _).card = (picks J).card
      rw [picks_update, insert_eq_of_mem hp]
    simpa only [P, hcnt] using hb (Function.update J p (some i))
  -- Replacing a common differential would strictly improve the maximal choice.
  have hz (p : ι) (hp : p ∉ picks J) (i : Slot) : P p i = 0 := by
    have hdet : (C.submatrix id (Function.update J p (some i))).det = 0 := by
      by_contra hdet
      have hg := hmax (Function.update J p (some i)) (mem_filter.mpr ⟨mem_univ _, hdet⟩)
      change (picks _).card ≤ (picks J).card at hg
      rw [picks_update, card_insert_of_notMem hp] at hg
      omega
    apply (Int.cast_eq_zero (α := ℚ)).mp
    simp only [P, he, hdet, mul_zero]
  have hexp := expand_col C d J e he hz
  rcases (show cnt J = 0 ∨ cnt J = 1 ∨ cnt J = 2 by omega) with h0 | h1 | h2
  · -- All three columns vanish, so any nonzero bounded vector works.
    have hs : picks J = ∅ := card_eq_zero.mp h0
    have hz' (i : Slot) (k : ι) : C k (some i) = 0 := by
      have hh := hexp i k
      rw [hs, sum_empty] at hh
      exact (mul_eq_zero.mp hh).resolve_left htq
    refine ⟨fun _ => 1, ?_, ?_, ?_⟩
    · intro hu
      have := congrFun hu (0 : Slot)
      simp at this
    · intro i
      rw [abs_one]
      have hceil : (1 : ℝ) ≤ ↑⌈3 * T⌉₊ := (show 1 ≤ 3 * T by linarith).trans (Nat.le_ceil _)
      exact_mod_cast hceil
    · intro k
      simp [hz']
  · -- A single row of Cramer numerators reduces the problem to pigeonholing.
    obtain ⟨p, hs⟩ := card_eq_one.mp (show (picks J).card = 1 from h1)
    have hv (i : Slot) : |(P p i : ℝ)| < T ^ 2 := by
      simpa [h1] using hP p (by simp [hs]) i
    obtain ⟨u, hu, hul, hvu⟩ := pigeonhole hT (P p) hv
    refine ⟨u, hu, hul, fun k => ?_⟩
    suffices hh : (e J : ℚ) * (∑ i, (u i : ℚ) * C k (some i)) = 0 from
      (mul_eq_zero.mp hh).resolve_left htq
    calc
      _ = C k (J p) * ((∑ i, u i * P p i : ℤ) : ℚ) := by
        rw [mul_sum, Int.cast_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Int.cast_mul, mul_left_comm, hexp i k, hs, sum_singleton]
        unfold P
        ring
      _ = _ := by simp [hvu]
  · -- Expand a missing column. Its coefficient is the nonzero chosen minor.
    obtain ⟨p, q, hpq, hs⟩ := card_eq_two.mp (show (picks J).card = 2 from h2)
    have hp : p ∈ picks J := by simp [hs]
    have hq : q ∈ picks J := by simp [hs]
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists.mp (mem_filter.mp hp).2
    obtain ⟨b, hbb⟩ := Option.ne_none_iff_exists.mp (mem_filter.mp hq).2
    refine two_cols a b (e J) (P p) (P q) (fun k i => C k (some i)) ht ?_ ?_ ?_ ?_
    · simpa [h2] using hb J
    · intro i
      simpa [h2] using hP p hp i
    · intro i
      simpa [h2] using hP q hq i
    · intro i k
      simpa only [hs, sum_pair hpq, ← ha, ← hbb, P] using hexp i k

end MixPow.Short

end

/- ShortNormal -/
section

/-! Short integral relations from small minors in the six original coordinates. -/
namespace MixPow
open Short

theorem short_normal {ι : Type} [Fintype ι] [DecidableEq ι] {n X : ℕ} {a b : Slot → ℕ}
    {Z : Matrix ι Col ℚ} {D : ℤ} {Δ : (ι → Col) → ℤ}
    (h : Rep n a b) (hn : 1 ≤ n) (hX : n ≤ X) (hc : Fintype.card ι ≤ 6)
    (hD : D ≠ 0) (hd : ∀ J, (Z.submatrix id J).det = (Δ J : ℚ) / D)
    (hne : ∃ J : ι → Col, (Z.submatrix id J).det ≠ 0)
    (ht : ∀ k i j, 2*(a i:ℚ)*Z k (.inl i) + 3*(b i:ℚ)^2*Z k (.inr i) =
      2*(a j:ℚ)*Z k (.inl j) + 3*(b j:ℚ)^2*Z k (.inr j))
    (hsmall : ∀ J, |(Δ J:ℝ)| < (1/(6:ℝ)^13)*(X:ℝ)^(-(1/2:ℝ))*
      ∏ i,(Short.coord a b (J i):ℝ)) :
    ∃ u : Slot → ℤ, u ≠ 0 ∧ (∀ i, |u i| ≤ (⌈3*(X:ℝ)^(1/6:ℝ)⌉₊:ℤ)) ∧
      ∀ k, ∑ i, (u i:ℚ) * (2*(b i:ℚ)*Z k (.inl i) - 3*(a i:ℚ)*Z k (.inr i)) = 0 := by
  have ht' : ∀ k i j, dn a b Z k i = dn a b Z k j := ht
  have hT : 1 ≤ (X:ℝ)^(1/6:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn.trans hX) (by norm_num)
  let d := 6 * (n:ℚ) * 6^Fintype.card ι * D
  have hd' : d ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hD)
  have hh (J : ι → Option Slot) : ∃ e : ℤ,
      (e:ℚ) = d * ((forms n a b Z).submatrix id J).det ∧
        |(e:ℝ)| < ((X:ℝ)^(1/6:ℝ))^(3-cnt J) := by
    obtain ⟨e,he⟩ := integral_minor h hn hD hd ht' J
    exact ⟨e,he,minor_bound h hn hX hc hD hd hsmall J he⟩
  obtain ⟨u,hu,hb,hs⟩ := plucker hT hd' (forms_nondegenerate h hn hne ht') hh
  refine ⟨u,hu,hb,fun k => ?_⟩
  have hk := hs k
  simp only [forms, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div] at hk
  exact (div_eq_zero_iff.mp hk).resolve_right (by positivity)

end MixPow

end
