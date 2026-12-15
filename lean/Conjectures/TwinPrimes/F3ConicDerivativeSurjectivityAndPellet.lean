import Mathlib

namespace ConicFiber
open Polynomial
abbrev F := ZMod 3
abbrev P := Polynomial F
noncomputable def pol (n : ℕ) (c : Fin n → F) : P := ∑ i : Fin n, C (c i) * X ^ i.val
def Low (n : ℕ) (f : P) := f = 0 ∨ f.natDegree < n

lemma low_iff {n : ℕ} {f : P} : Low n f ↔ ∀ i, n ≤ i → f.coeff i = 0 := by
  constructor
  · rintro (rfl|h) i hi
    · simp
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro h
    by_cases he : f = 0
    · exact .inl he
    right
    by_contra! ge
    exact leadingCoeff_ne_zero.mpr he (h _ ge)

lemma coef (n : ℕ) (c : Fin n → F) (i : Fin n) : (pol n c).coeff i.val = c i := by
  rw [pol, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow]
    simp [Fin.val_ne_of_ne hj.symm]
  · simp

lemma low_pol (n : ℕ) (c : Fin n → F) : Low n (pol n c) := by
  apply low_iff.mpr
  intro i hi
  rw [pol, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C_mul_X_pow]
  split <;> first | omega | rfl

lemma repr_low {n : ℕ} {f : P} (h : Low n f) : ∃ c, f = pol n c := by
  refine ⟨fun i => f.coeff i.val, ?_⟩
  ext i
  by_cases hi : i < n
  · exact (coef n (fun i => f.coeff i.val) ⟨i,hi⟩).symm
  rw [low_iff.mp h i (by omega), low_iff.mp (low_pol _ _) i (by omega)]

lemma inj_pol (n : ℕ) : Function.Injective (pol n) := by
  intro x y h
  funext i
  rw [← coef n x i, h, coef]

lemma low_sub {f g : P} {n : ℕ} (hf : Low n f) (hg : Low n g) : Low n (f-g) := by
  apply low_iff.mpr
  intro i hi
  rw [coeff_sub, low_iff.mp hf _ hi, low_iff.mp hg _ hi, sub_zero]

lemma cube_inj : Function.Injective (fun f : P => f ^ 3) := by
  intro f g h
  apply (expand_inj (R := F) (p := 3) (by decide)).mp
  rw [ZMod.expand_card, ZMod.expand_card]
  exact h

lemma ker {π : P} {r n : ℕ} (hp : π.Monic) (hr : π.natDegree = r)
    (hs : Squarefree π) (f g : P) (hf : Low n f) (hg : Low n g) :
    derivative (π * f) = derivative (π * g) ↔
    ∃ x : Fin ((n - 2 * r + 2) / 3) → F, f - g = π ^ 2 * pol _ x ^ 3 := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub]
  constructor
  · intro he
    obtain ⟨z, hz⟩ : ∃ z : P, z ^ 3 = π * (f - g) := by
      have h := expand_contract 3 he (by decide)
      rw [ZMod.expand_card] at h
      exact ⟨_, h⟩
    obtain ⟨u, rfl⟩ := (hs.dvd_pow_iff_dvd (n := 3) (by decide)).mp
      (show π ∣ z ^ 3 by rw [hz]; exact dvd_mul_right _ _)
    have hu : f - g = π ^ 2 * u ^ 3 := by
      apply mul_left_cancel₀ hp.ne_zero
      rw [← hz]
      ring
    have hlow : Low ((n - 2 * r + 2) / 3) u := by
      by_cases h : u = 0
      · exact .inl h
      have hfg := low_sub hf hg
      rw [hu] at hfg
      have hn := mul_ne_zero (pow_ne_zero 2 hp.ne_zero) (pow_ne_zero 3 h)
      have hd := hfg.resolve_left hn
      rw [natDegree_mul (pow_ne_zero 2 hp.ne_zero) (pow_ne_zero 3 h),
        natDegree_pow, natDegree_pow, hr] at hd
      exact .inr (by omega)
    obtain ⟨x, rfl⟩ := repr_low hlow
    exact ⟨x, hu⟩
  · rintro ⟨x, hx⟩
    rw [hx, show π * (π ^ 2 * pol _ x ^ 3) = (π * pol _ x) ^ 3 by ring, derivative_pow]
    rw [(CharP.cast_eq_zero_iff F 3 3).mpr (dvd_refl _), map_zero, zero_mul, zero_mul]

lemma uniq {h p q : P} (hh : h ≠ 0) (hp : p.Monic) (hq : q.Monic)
    (hd : q.natDegree ≤ p.natDegree) (hs : Squarefree p)
    (h₁ : derivative (p * h) = 0) (h₂ : derivative (q * h) = 0) : p = q := by
  rw [derivative_mul] at h₁ h₂
  have he : derivative p * q = p * derivative q := by
    apply mul_right_cancel₀ hh
    linear_combination q * h₁ - p * h₂
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le hp hq
  · have hc : IsCoprime p (derivative p) := PerfectField.separable_iff_squarefree.mpr hs
    apply hc.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_right _ _
  · exact hd

def Good (k : ℕ) (u : P) : Prop :=
  Low (k - 1) (u - derivative (X ^ k)) ∧
  ∀ i : ℕ, i % 3 = 2 → (u - derivative (X ^ k)).coeff i = 0

noncomputable def out (p : P) (n : ℕ) (c : Fin n → F) :=
  derivative (p * (X ^ n + pol n c))

lemma good_out {n r : ℕ} {p : P} (hp : p.Monic) (hr : p.natDegree = r)
    (c : Fin n → F) : Good (n+r) (out p n c) := by
  have hdeg : (pol n c).natDegree ≤ n := by
    rcases low_pol n c with he|he
    · simp [he]
    exact he.le
  have hle : (X ^ n + pol n c).natDegree ≤ n :=
    natDegree_add_le_of_degree_le (by simp) hdeg
  constructor
  · apply low_iff.mpr
    intro i hi
    rw [coeff_sub, out, coeff_derivative, coeff_derivative]
    have h : (p * (X ^ n + pol n c)).coeff (i+1) = (X ^ (n+r) : P).coeff (i+1) := by
      by_cases he : i+1 = n+r
      · rw [he, add_comm n r, coeff_mul_add_eq_of_natDegree_le hr.le hle,
          ← hr, coeff_natDegree, hp.leadingCoeff, coeff_add,
          low_iff.mp (low_pol n c) n le_rfl]
        simp
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by omega)),
        coeff_X_pow, ite_eq_right he]
    rw [h, sub_self]
  · intro i hi
    have h : (i : F) + 1 = 0 := by
      rw [← Nat.cast_add_one, CharP.cast_eq_zero_iff F 3]
      omega
    rw [coeff_sub, out, coeff_derivative, coeff_derivative, h, mul_zero, mul_zero, sub_self]

lemma good_high {k : ℕ} {u : P} (hu : Good k u) (hk : ¬ 3 ∣ k) :
    u ≠ 0 ∧ u.natDegree = k - 1 := by
  have he (i : ℕ) (hi : k-1 ≤ i) : u.coeff i = (X ^ k : P).coeff (i+1) * (↑i + 1) := by
    have h := low_iff.mp hu.1 i hi
    rwa [coeff_sub, coeff_derivative, sub_eq_zero] at h
  have hn : u.coeff (k - 1) ≠ 0 := by
    rw [he _ le_rfl, coeff_X_pow, ← Nat.cast_add_one,
        show k - 1 + 1 = k by omega, ite_eq_left rfl, one_mul]
    exact mt (CharP.cast_eq_zero_iff F 3 k).mp hk
  refine ⟨fun h => hn (by simp [h]), natDegree_eq_of_le_of_coeff_ne_zero ?_ hn⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [he _ hi.le, coeff_X_pow, ite_eq_right (by omega), zero_mul]

lemma pert {n r : ℕ} {p h u : P} (hr : p.natDegree = r) (hk : ¬ 3 ∣ n + r)
    (hd : 2*r + h.natDegree < n) (hu : Good (n+r) u) :
    u ≠ 0 ∧ u.natDegree = n+r-1 ∧
    u + derivative (p*h) ≠ 0 ∧ (u + derivative (p*h)).natDegree = n+r-1 ∧
    ∀ j : ℕ, r + h.natDegree ≤ j → (u + derivative (p*h)).coeff j = u.coeff j := by
  have he (j : ℕ) (hj : r + h.natDegree ≤ j) :
      (u + derivative (p*h)).coeff j = u.coeff j := by
    rw [coeff_add, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by omega)),
      zero_mul, add_zero]
  obtain ⟨hn,hu'⟩ := good_high hu hk
  have ht : (u + derivative (p*h)).coeff (n+r-1) ≠ 0 := by
    rw [he _ (by omega), ← hu', coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  refine ⟨hn,hu',fun h₀ => ht (by rw [h₀, coeff_zero]), ?_, he⟩
  apply natDegree_eq_of_le_of_coeff_ne_zero _ ht
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [he _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

-- Read just the two unrestricted coefficients in each block of three.
noncomputable def readCoeffs (d : ℕ) (u : P) : Fin d → F :=
  fun i => u.coeff (i.val + i.val / 2)

lemma recover {n r : ℕ} {u v : P} (hn : 2 * r < n) (hu : Good (n+r) u)
    (hv : Good (n+r) v)
    (he : readCoeffs (n - (n - 2*r + 2)/3) u = readCoeffs (n - (n - 2*r + 2)/3) v) :
    u = v := by
  ext j
  by_cases h₁ : n+r-1 ≤ j
  · have ha := low_iff.mp hu.1 j h₁
    have hb := low_iff.mp hv.1 j h₁
    rw [coeff_sub, sub_eq_zero] at ha hb
    exact ha.trans hb.symm
  by_cases h₂ : j % 3 = 2
  · have ha := hu.2 j h₂
    have hb := hv.2 j h₂
    rw [coeff_sub, sub_eq_zero] at ha hb
    exact ha.trans hb.symm
  have hi : j - j/3 < n - (n - 2*r + 2)/3 := by omega
  have h := congrFun he ⟨_, hi⟩
  change u.coeff (j - j/3 + (j - j/3)/2) = v.coeff (j - j/3 + (j - j/3)/2) at h
  rwa [show j - j/3 + (j - j/3)/2 = j by omega] at h

lemma out_eq {n : ℕ} {p : P} {a b : Fin n → F} (h : out p n a = out p n b) :
    derivative (p * pol n a) = derivative (p * pol n b) := by
  unfold out at h
  rw [mul_add, mul_add, map_add, map_add] at h
  exact add_left_cancel h

set_option maxHeartbeats 500000 in
lemma onto {n r : ℕ} {p : P} (hn : 2*r < n) (hp : p.Monic)
    (hr : p.natDegree = r) (hs : Squarefree p) (u : P) (hu : Good (n+r) u) :
    ∃ c, out p n c = u := by
  classical
  let m := (n - 2*r + 2)/3
  let d := n - m
  let T := out p n
  let rep := Function.invFun T
  -- Give each input a coordinate relative to a fixed member of its fiber.
  have coords (c : Fin n → F) :
      ∃ x : Fin m → F, pol n c - pol n (rep (T c)) = p ^ 2 * pol m x ^ 3 := by
    apply (ker hp hr hs _ _ (low_pol _ c) (low_pol _ _)).mp
    have h : T (rep (T c)) = T c := Function.invFun_eq ⟨c, rfl⟩
    exact out_eq (a := c) (b := rep (T c)) (p := p) h.symm
  choose x hx using coords
  let enc := fun c => (readCoeffs d (T c), x c)
  have hb : Function.Bijective enc := by
    apply (Fintype.bijective_iff_injective_and_card enc).mpr
    constructor
    · intro a b hab
      have ht : T a = T b :=
        recover hn (good_out hp hr a) (good_out hp hr b) (congrArg Prod.fst hab)
      have he : x a = x b := congrArg Prod.snd hab
      have ha := hx a
      rw [ht, he, ← hx b] at ha
      exact inj_pol n (sub_left_inj.mp ha)
    · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_add]
      rw [show d + m = n by unfold d m; omega]
  obtain ⟨c,hc⟩ := hb.2 (readCoeffs d u, 0)
  exact ⟨c, recover hn (good_out hp hr c) hu (congrArg Prod.fst hc)⟩
end ConicFiber

open ConicFiber

theorem Conjectures.TwinPrimes.F3ConicDerivativeSurjectivityAndPellet : ((
  (∀ (n r : ℕ) (h π : Polynomial (ZMod 3)),
    2 * r < n → ¬(3 ∣ n + r) → π.Monic → π.natDegree = r → Squarefree π →
    let N : ℕ := n + r - 1;
    let m : ℕ := (n - 2 * r + 2) / 3;
    let poly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
      fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
    let monicPoly : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
      fun k c => Polynomial.X ^ k + poly k c;
    let isV : Polynomial (ZMod 3) → Prop :=
      fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
    let isA : Polynomial (ZMod 3) → Prop :=
      fun U => isV (U - Polynomial.derivative (Polynomial.X ^ (n + r)));
    (Function.Injective (fun x : Fin m → ZMod 3 => π ^ 2 * poly m x ^ 3)) ∧
    (∀ F₁ F₂ : Polynomial (ZMod 3),
      (F₁ = 0 ∨ F₁.natDegree < n) → (F₂ = 0 ∨ F₂.natDegree < n) →
      (Polynomial.derivative (π * F₁) = Polynomial.derivative (π * F₂) ↔
        ∃ x : Fin m → ZMod 3, F₁ - F₂ = π ^ 2 * poly m x ^ 3)) ∧
    (∀ c : Fin n → ZMod 3, isA (Polynomial.derivative (π * monicPoly n c))) ∧
    (∀ U : Polynomial (ZMod 3), isA U →
      ∃ c : Fin n → ZMod 3, Polynomial.derivative (π * monicPoly n c) = U) ∧
    (h ≠ 0 → 2 * r + h.natDegree < n → ∀ U : Polynomial (ZMod 3), isA U →
      U ≠ 0 ∧ U.natDegree = N ∧
      U + Polynomial.derivative (π * h) ≠ 0 ∧
      (U + Polynomial.derivative (π * h)).natDegree = N ∧
      ∀ j : ℕ, r + h.natDegree ≤ j →
        (U + Polynomial.derivative (π * h)).coeff j = U.coeff j)) ∧
  (∀ (r : ℕ) (h π₁ π₂ : Polynomial (ZMod 3)),
    h ≠ 0 → π₁.Monic → π₁.natDegree = r → Squarefree π₁ →
    π₂.Monic → π₂.natDegree = r → Squarefree π₂ →
    Polynomial.derivative (π₁ * h) = 0 → Polynomial.derivative (π₂ * h) = 0 → π₁ = π₂) ∧
  (∀ (π g A p : Polynomial (ZMod 3)),
    g ∣ π → Squarefree π → Irreducible p → ¬(p ∣ π) → p ∣ A →
    (p ∣ Polynomial.derivative (π * g * A) ↔ p ∣ Polynomial.derivative A)) ∧
  (∀ (K : Type) [Field K] [Fintype K],
    ringChar K = 3 →
    Function.Bijective (fun x : K => x ^ 3) ∧
    ∀ a b : K, b ≠ 0 → ∃! c : K, ∀ x : K, a + b * x ^ 3 = b * (x + c) ^ 3)
)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n r h p hn hk hp hr hs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y he
      exact inj_pol _ (cube_inj (mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) he))
    · intro f g hf hg
      exact ker hp hr hs f g hf hg
    · intro c
      exact good_out hp hr c
    · intro u hu
      exact onto hn hp hr hs u hu
    · intro _ hd u hu
      exact pert hr hk hd hu
  · intro r h p q hh hp hr hs hq hq' _ h₁ h₂
    exact uniq hh hp hq (by omega) hs h₁ h₂
  · intro π g A p hg _ hp hn ha
    rw [Polynomial.derivative_mul, dvd_add_right (dvd_mul_of_dvd_right ha _)]
    constructor
    · intro he
      rcases hp.prime.dvd_or_dvd he with h|h
      · rcases hp.prime.dvd_or_dvd h with h'|h'
        · exact (hn h').elim
        · exact (hn (dvd_trans h' hg)).elim
      · exact h
    exact fun h => dvd_mul_of_dvd_right h _
  · intro K _ _ hk
    let _ : CharP K 3 := hk ▸ ringChar.charP K
    have hi : Function.Injective (fun x : K => x ^ 3) := frobenius_inj K 3
    have ho := Finite.injective_iff_surjective.mp hi
    refine ⟨⟨hi,ho⟩, ?_⟩
    intro a b hb
    obtain ⟨c,hc⟩ := ho (a/b)
    change c ^ 3 = a/b at hc
    refine ⟨c, ?_, ?_⟩
    · intro x
      rw [add_pow_char, mul_add, hc, mul_div_cancel₀ _ hb, add_comm]
    · intro d hd
      apply hi
      change d ^ 3 = c ^ 3
      rw [hc, eq_div_iff hb, mul_comm]
      simpa using (hd 0).symm
