import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanDensityUnitFactor
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanDensityLeftFactor

open Finset
open scoped Classical

namespace AquilaDensityOneSidedProof

private abbrev unit (e _ _ : ℕ) : Prop := e = 1

private abbrev left (e k l : ℕ) : Prop := 1 < e.gcd k ∧ e.gcd l = 1

private abbrev right (e k l : ℕ) : Prop := left e l k

private abbrev oneSide (e k l : ℕ) : Prop := e.gcd k = 1 ∨ e.gcd l = 1

private noncomputable def kernel (P : ℕ → ℕ → ℕ → Prop)
    [∀ e k l, Decidable (P e k l)]
    (N a q t D k l R : ℕ) (I : Finset ℕ) : ℝ := by
  classical
  let s := k.lcm l
  let g := k.gcd l
  let B := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
  let E := fun (u v : ℕ) => ∏ p ∈ u.primeFactors.filter
    (fun p => ¬ p^u.factorization p ∣ v), p^u.factorization p
  exact (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
      (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
    ∑ m ∈ (s/g).divisors.filter (fun m =>
      R < g*m^2 ∧ B < E (g*m) l ∧ B < E (g*m) k),
      ∑ d ∈ m.divisors.filter (fun d => R < g*d ∧ P (m/d) (k/g) (l/g)),
        (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
          (((I.card : ℝ)*(D.totient : ℝ)) / ((D : ℝ)*(g : ℝ)*(d : ℝ)))) /
    ((s/g : ℕ) : ℝ)

private theorem reduced_lcm {k l : ℕ} (hg : 0 < k.gcd l) :
    (k/k.gcd l)*(l/k.gcd l) = k.lcm l/k.gcd l := by
  rw [Nat.div_mul_div_comm (Nat.gcd_dvd_left k l) (Nat.gcd_dvd_right k l),
    ← Nat.gcd_mul_lcm k l, Nat.mul_div_mul_left _ _ hg]

private theorem separate_weight {e k l : ℕ} (hp : 0 < e) (he : e ∣ k*l) (z : ℝ) :
    (if oneSide e k l then z else 0) =
      (if unit e k l then z else 0) + (if left e k l then z else 0) +
        (if right e k l then z else 0) := by
  by_cases h : e = 1
  · subst e
    simp [oneSide, unit, left, right]
  have hk : 0 < e.gcd k := Nat.gcd_pos_of_pos_left _ hp
  have hl : 0 < e.gcd l := Nat.gcd_pos_of_pos_left _ hp
  have hnot : ¬(e.gcd k = 1 ∧ e.gcd l = 1) := by
    rintro ⟨hk', hl'⟩
    have hc : e.Coprime (k*l) := Nat.Coprime.mul_right hk' hl'
    exact h (Nat.eq_one_of_dvd_coprimes hc (dvd_refl e) he)
  by_cases hk' : e.gcd k = 1
  · have hl' : 1 < e.gcd l := by omega
    simp [oneSide, unit, left, right, h, hk', hl']
  by_cases hl' : e.gcd l = 1
  · have hk'' : 1 < e.gcd k := by omega
    simp [oneSide, unit, left, right, h, hk', hl', hk'']
  · simp [oneSide, unit, left, right, h, hk', hl']

private theorem kernel_split (N a q t D k l R : ℕ) (I : Finset ℕ) :
    kernel oneSide N a q t D k l R I =
      kernel unit N a q t D k l R I +
      kernel left N a q t D k l R I + kernel right N a q t D k l R I := by
  classical
  simp only [kernel, ← add_div, ← Finset.sum_add_distrib]
  apply congrArg (fun v : ℝ => v/((k.lcm l/k.gcd l : ℕ) : ℝ))
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro m hm
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hmD := Nat.mem_divisors.mp (mem_filter.mp hm).1
  have hdD := Nat.dvd_of_mem_divisors hd
  have hg : 0 < k.gcd l := by
    by_contra! h
    have h0 : k.gcd l = 0 := by omega
    exact hmD.2 (by simp [h0])
  have he : m/d ∣ (k/k.gcd l)*(l/k.gcd l) := by
    rw [reduced_lcm hg]
    exact (Nat.div_dvd_of_dvd hdD).trans hmD.1
  have hp : 0 < m/d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors (mem_filter.mp hm).1) hdD)
    (Nat.pos_of_mem_divisors hd)
  by_cases hR : R < (k.gcd l)*d
  · simpa only [hR, true_and] using separate_weight hp he
      ((d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
        (((I.card : ℝ)*(D.totient : ℝ)) / ((D : ℝ)*(k.gcd l : ℝ)*(d : ℝ))))
  · simp only [hR, false_and, ite_false, add_zero]

private theorem kernel_swap (N a q t D k l R : ℕ) (I : Finset ℕ) :
    kernel right N a q t D k l R I = kernel left N a t q D l k R I := by
  classical
  unfold kernel
  dsimp only
  rw [Nat.gcd_comm l k, Nat.lcm_comm l k]
  congr 1
  have hb : (Finset.range (k.lcm l)).filter (fun b : ℕ =>
      (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l) =
      (Finset.range (k.lcm l)).filter (fun b : ℕ =>
      (a*t*b) % l = N % l ∧ (a*q*b) % k = N % k) :=
    filter_congr fun _ _ => and_comm
  apply sum_congr hb
  intro b hb
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro m hm
  tauto

private noncomputable def mark (N h U q v : ℕ) : ℝ := by
  classical
  exact ∑ d ∈ (q/v).divisors.filter (fun d =>
      U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
        (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
    (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)

private noncomputable def baseSource (N a q J : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
    x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))

private noncomputable def source (N a q J K : ℕ) : Finset (ℕ × ℕ) :=
  (baseSource N a q J).filter (fun x => K < x.1*x.2)

private noncomputable def weight (x : ℕ × ℕ) : ℝ :=
  (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2

private abbrev edge (U H q t : ℕ) : Prop :=
  q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)

private abbrev channel (R G G₀ q t : ℕ) (x y : ℕ × ℕ) : Prop :=
  R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧ (x.1*x.2).gcd (y.1*y.2) ≤ G₀ ∧
    (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t

private def cell (N a M R q t v z : ℕ) : Finset ℕ :=
  (Finset.Ico R (2*R)).filter (fun r : ℕ =>
    M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)

private theorem channel_filter (N a q t J K R G G₀ : ℕ) (x : ℕ × ℕ) :
    (baseSource N a t J).filter (fun y => K < y.1*y.2 ∧ channel R G G₀ q t x y) =
      (source N a t J K).filter (channel R G G₀ q t x) :=
  (Finset.filter_filter _ _ _).symm

private noncomputable def moment (P : ℕ → ℕ → ℕ → Prop)
    [∀ e k l, Decidable (P e k l)]
    (N a h U V W M J K R G G₀ H : ℕ) : ℝ := by
  classical
  let Q : Finset ℕ := (Finset.Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
    q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
  let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
  exact ∑ q ∈ Q, ∑ t ∈ Q.filter (edge U H q),
    ∑ v ∈ VQ q, ∑ z ∈ VQ t,
      ∑ x ∈ source N a q J K,
        ∑ y ∈ (baseSource N a t J).filter (fun y => K < y.1*y.2 ∧ channel R G G₀ q t x y),
        mark N h U q v * mark N h U t z * weight x * weight y *
          kernel P N a q t (h*N) (x.1*x.2) (y.1*y.2) R (cell N a M R q t v z)

private theorem moment_split (N a h U V W M J K R G G₀ H : ℕ) :
    moment oneSide N a h U V W M J K R G G₀ H =
      moment unit N a h U V W M J K R G G₀ H +
        moment left N a h U V W M J K R G G₀ H +
        moment right N a h U V W M J K R G G₀ H := by
  classical
  simp only [moment, kernel_split, mul_add, Finset.sum_add_distrib]

private theorem sum_swap_filtered {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α → β → Prop) (Q : β → α → Prop)
    [∀ a, DecidablePred (P a)] [∀ b, DecidablePred (Q b)]
    (f : α → β → ℝ) (g : β → α → ℝ)
    (hPQ : ∀ a b, P a b ↔ Q b a) (hfg : ∀ a b, f a b = g b a) :
    (∑ a ∈ S, ∑ b ∈ T.filter (P a), f a b) =
      ∑ b ∈ T, ∑ a ∈ S.filter (Q b), g b a := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [hPQ, hfg]

private theorem moment_swap (N a h U V W M J K R G G₀ H : ℕ) :
    moment right N a h U V W M J K R G G₀ H =
      moment left N a h U V W M J K R G G₀ H := by
  classical
  simp only [moment, channel_filter]
  apply sum_swap_filtered
  · intro q t
    simp only [edge, Nat.gcd_comm t q, or_comm (a := t+H < q)]
  · intro q t
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro z hz
    apply sum_congr rfl
    intro v hv
    apply sum_swap_filtered
    · intro x y
      simp only [channel, Nat.gcd_comm (y.1*y.2) (x.1*x.2),
        Nat.lcm_comm (y.1*y.2) (x.1*x.2), max_comm t q, min_comm t q]
    · intro x y
      have hc : cell N a M R q t v z = cell N a M R t q z v := by
        unfold cell
        apply filter_congr
        intro r hr
        tauto
      rw [hc, kernel_swap]
      ring

private theorem bound_sum {a b c d e : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) (he : |b| ≤ e) :
    |a+b+b| ≤ c+d+e :=
  (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans
    (add_le_add (add_le_add ha hb) he))

end AquilaDensityOneSidedProof

open AquilaDensityOneSidedProof in
set_option maxHeartbeats 2500000 in
theorem Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanDensityOneSided : (by
  classical
  exact
    let A := fun (N h U q v : ℕ) =>
      ∑ d ∈ (q/v).divisors.filter (fun d =>
          U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
            (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)
    let S := fun (N a q J : ℕ) =>
      ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
        x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))
    let w := fun x : ℕ × ℕ =>
      (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2
    let F := fun (N a q t D k l R : ℕ) (I : Finset ℕ) =>
      let s := k.lcm l
      let g := k.gcd l
      let Bₛ := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
      let E := fun (u v : ℕ) => ∏ p ∈ u.primeFactors.filter
        (fun p => ¬ p^u.factorization p ∣ v), p^u.factorization p
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ (s/g).divisors.filter (fun m =>
          R < g*m^2 ∧ Bₛ < E (g*m) l ∧ Bₛ < E (g*m) k),
          ∑ d ∈ m.divisors.filter (fun d => R < g*d ∧ ((m/d).gcd (k/g) = 1 ∨ (m/d).gcd (l/g) = 1)),
            (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
              (((I.card : ℝ)*(D.totient : ℝ)) / ((D : ℝ)*(g : ℝ)*(d : ℝ)))) / ((s/g : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
      let K := ⌊(N : ℝ)^(1/250 : ℝ)⌋₊
      let G := ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊
      let G₀ := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(1/10 : ℝ)⌋₊
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ R → (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        let Q : Finset ℕ := (Finset.Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
          q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
        let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
        |∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)),
          ∑ v ∈ VQ q, ∑ z ∈ VQ t,
            let I := (Finset.Ico R (2*R)).filter (fun r : ℕ =>
              M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
            ∑ x ∈ (S N a q J).filter (fun x : ℕ × ℕ => K < x.1*x.2), ∑ y ∈ (S N a t J).filter (fun y : ℕ × ℕ =>
              K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
                (x.1*x.2).gcd (y.1*y.2) ≤ G₀ ∧
                (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t),
                A N h U q v * A N h U t z * w x * w y *
                  F N a q t (h*N) (x.1*x.2) (y.1*y.2) R I| ≤ C * (N : ℝ)^2 / ((R : ℝ)*L^52)) := by
  classical
  obtain ⟨C, hC, T, hT, hu⟩ := Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanDensityUnitFactor
  obtain ⟨D, hD, S₀, hS₀, hl⟩ := Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanDensityLeftFactor
  refine ⟨C+D+D, by positivity, max T S₀, hT.trans (le_max_left ..), ?_⟩
  intro N hN he L U M J K G G₀ H a h V W R ha hh hha haN haL hhL hVL hVW hW hR hRN
  have hU := hu N ((le_max_left T S₀).trans hN) he a h V W R
    ha hh hha haN haL hhL hVL hVW hW hR hRN
  have hL := hl N ((le_max_right T S₀).trans hN) he a h V W R
    ha hh hha haN haL hhL hVL hVW hW hR hRN
  change |moment unit N a h U V W M J K R G G₀ H| ≤ _ at hU
  change |moment left N a h U V W M J K R G G₀ H| ≤ _ at hL
  change |moment oneSide N a h U V W M J K R G G₀ H| ≤ _
  rw [moment_split, moment_swap]
  exact (bound_sum hU hL hL).trans_eq (by ring)
