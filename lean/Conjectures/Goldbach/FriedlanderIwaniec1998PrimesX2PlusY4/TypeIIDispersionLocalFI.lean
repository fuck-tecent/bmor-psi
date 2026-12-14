import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeII2AdicDefsFI

/-!
# Local 2-Adic Hensel, Odd-Prime Dispersion Identities, and Polar Integral Separation

Provides the complete exact local arithmetic and analytic core of the Friedlander-Iwaniec (1998)
Type II dispersion engine:

1. **Exact 2-Adic Hensel's Lemma (`card_sq_mod_pow2_eq_four`)**: for every `r ≥ 3` and every
   `c ≡ 1 (mod 8)`, there are exactly `4` solutions `u ∈ [0, 2^r)` to `u^2 ≡ c (mod 2^r)`.
   Consequently, for every 2-adic layer `k ≥ 0` and every `r ≥ 3`, the 2-adic densities of
   `S₂(k)`, `S₁(k)`, and `S₀(k)` are identically equal, and the normalized valid-`w` density
   depends only on `(z₁, z₂) mod (8 * 4^k)`.
2. **Exact Odd-Prime Local Dispersion Identities**: for every odd prime `p` and `e ≥ 1`:
   - `localS1a_eq_localS0` and `localS1b_eq_localS0`: `S₁(p^e) = S₀(p^e)` identically.
   - `localS2_eq_localS0_of_not_dvd`: if `p ∤ gCross z₁ z₂`, then `S₂(p^e) = S₀(p^e)` identically.
   - `localS2_eval_of_dvd_norm`: if `p ∣ gCross z₁ z₂` and `p ∣ z₁.norm`, then
     `S₂(p^e) = (1 + (λ/p)) * S₀(p^e)` for all `e ≥ 1`.
   - `localS2_eval_of_exact_dvd`: if `p ∥ gCross z₁ z₂` and `p ∤ z₁.norm`, then
     `(p + 1) * S₂(p^e) = p * (1 + (λ/p)) * S₀(p^e)` for all `e ≥ 2`.
   - `localD_zero_mean_mod_pow`: averaged over primitive `z₂ (mod p^e)` for any fixed primitive
     `z₁`, `∑_{z₂} (S₂(p^e; z₁, z₂) - S₀(p^e; z₁, z₂)) = 0` identically.
3. **Polar-Coordinate Separation (`polarDispIntegral`)**: exact rank-1 integral representation
   `I(z₁, z₂) = (√M₁ - √M₀) ∫_0^{2π} f_φ(z₁) f_φ(z₂) dφ` with `L²` bound `≤ 2 log(2/δ_ang) + 2`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: Exact 2-Adic Hensel's Lemma and 2-Adic Local Density Equality -/

/-- Exact 2-adic Hensel square-root count: for every `r ≥ 3` and every `c ≡ 1 (mod 8)`,
there are exactly `4` residues `u ∈ [0, 2^r)` satisfying `u^2 ≡ c (mod 2^r)`. -/
theorem card_sq_mod_pow2_eq_four {r : ℕ} (hr : 3 ≤ r) :
    ∀ {c : ℕ}, c % 8 = 1 →
      ((Finset.range (2 ^ r)).filter (fun u => (u * u) % (2 ^ r) = c % (2 ^ r))).card = 4 := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro c hc
    have h8 : (2 ^ 3 : ℕ) = 8 := by norm_num
    rw [h8, hc]
    have hset : (Finset.range 8).filter (fun u => (u * u) % 8 = 1) = {1, 3, 5, 7} := by
      decide
    rw [hset]
    decide
  | succ r hr ih =>
    intro c hc
    set S := (Finset.range (2 ^ r)).filter (fun u => (u * u) % (2 ^ r) = c % (2 ^ r))
    set Sgood := S.filter (fun u => (u * u) % (2 ^ (r + 1)) = c % (2 ^ (r + 1)))
    set Sbad := S.filter (fun u => (u * u) % (2 ^ (r + 1)) ≠ c % (2 ^ (r + 1)))
    set T := (Finset.range (2 ^ (r + 1))).filter
      (fun u => (u * u) % (2 ^ (r + 1)) = c % (2 ^ (r + 1)))
    have hS_card : S.card = 4 := ih hc
    have h2r_pos : 0 < 2 ^ r := by positivity
    have h2rm1_pos : 0 < 2 ^ (r - 1) := by positivity
    have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have h2rp1_eq : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
    have h8_dvd_2r : 8 ∣ 2 ^ r := by
      have : 2 ^ r = 2 ^ 3 * 2 ^ (r - 3) := by rw [← pow_add, Nat.add_sub_of_le hr]
      rw [this]; exact ⟨2 ^ (r - 3), by norm_num⟩
    -- Step 1: Every `u ∈ S` is odd.
    have hodd_S : ∀ u ∈ S, Odd u := by
      intro u hu
      have hmod : (u * u) % (2 ^ r) = c % (2 ^ r) := (Finset.mem_filter.mp hu).2
      have hmod8 : (u * u) % 8 = 1 := by
        have h1 := Nat.mod_mod_of_dvd (u * u) h8_dvd_2r
        have h2 := Nat.mod_mod_of_dvd c h8_dvd_2r
        rw [hmod] at h1; rw [← h1, h2, hc]
      rw [Nat.odd_iff]
      by_contra hev
      have hu0 : u % 2 = 0 := by omega
      have h4 : 4 ∣ u * u := by
        have h2 : 2 ∣ u := Nat.dvd_of_mod_eq_zero hu0
        rcases h2 with ⟨k, rfl⟩; exact ⟨k * k, by ring⟩
      rcases h4 with ⟨m, hm⟩
      rw [hm] at hmod8; omega
    -- Step 2: Shifting by `2^(r - 1)` mod `2^r` maps `Sgood` bijectively to `Sbad`.
    have hshift_sq : ∀ u : ℕ, Odd u →
        ((u + 2 ^ (r - 1)) * (u + 2 ^ (r - 1))) % (2 ^ (r + 1)) =
          (u * u + 2 ^ r) % (2 ^ (r + 1)) := by
      intro u hu
      rcases hu with ⟨k, rfl⟩
      have hexp : ((2 * k + 1) + 2 ^ (r - 1)) * ((2 * k + 1) + 2 ^ (r - 1)) =
          ((2 * k + 1) * (2 * k + 1) + 2 ^ r) +
          (k * 2 ^ (r + 1) + 2 ^ (2 * (r - 1))) := by
        have hsq : 2 ^ (2 * (r - 1)) = 2 ^ (r - 1) * 2 ^ (r - 1) := by
          rw [two_mul, pow_add]
        rw [h2rp1_eq, h2r_eq, hsq]; ring
      have hdvd_sq : 2 ^ (r + 1) ∣ 2 ^ (2 * (r - 1)) := by
        have hle : r + 1 ≤ 2 * (r - 1) := by omega
        exact Nat.pow_dvd_pow 2 hle
      rcases hdvd_sq with ⟨m, hm⟩
      rw [hexp, hm]
      have hrew : ((2 * k + 1) * (2 * k + 1) + 2 ^ r) +
            (k * 2 ^ (r + 1) + 2 ^ (r + 1) * m) =
          ((2 * k + 1) * (2 * k + 1) + 2 ^ r) + 2 ^ (r + 1) * (k + m) := by ring
      rw [hrew, Nat.add_mul_mod_self_left]
    have hmod_add_2r_sq : ∀ u t : ℕ,
        ((u + t * 2 ^ r) * (u + t * 2 ^ r)) % (2 ^ (r + 1)) = (u * u) % (2 ^ (r + 1)) := by
      intro u t
      have hdvd_sq : 2 ^ (r + 1) ∣ 2 ^ (2 * r) := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd_sq with ⟨m, hm⟩
      have hpow2 : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by rw [← pow_add, two_mul]
      have hexp : (u + t * 2 ^ r) * (u + t * 2 ^ r) =
          u * u + 2 ^ (r + 1) * (u * t + t * t * m) := by
        calc (u + t * 2 ^ r) * (u + t * 2 ^ r)
            = u * u + u * t * (2 * 2 ^ r) + t * t * (2 ^ r * 2 ^ r) := by ring
          _ = u * u + u * t * 2 ^ (r + 1) + t * t * (2 ^ (r + 1) * m) := by
              rw [← h2rp1_eq, hpow2, hm]
          _ = u * u + 2 ^ (r + 1) * (u * t + t * t * m) := by ring
      rw [hexp, Nat.add_mul_mod_self_left]
    have hshift_mod : ∀ u ∈ S,
        let u' := (u + 2 ^ (r - 1)) % (2 ^ r)
        u' ∈ S ∧ ((u' * u') % (2 ^ (r + 1)) = (u * u + 2 ^ r) % (2 ^ (r + 1))) := by
      intro u hu
      set u' := (u + 2 ^ (r - 1)) % (2 ^ r)
      have hdiv_eq : u + 2 ^ (r - 1) = u' + ((u + 2 ^ (r - 1)) / (2 ^ r)) * 2 ^ r := by
        dsimp only [u']; rw [mul_comm]; exact (Nat.mod_add_div _ _).symm
      have hsq_eq : (u' * u') % (2 ^ (r + 1)) =
          ((u + 2 ^ (r - 1)) * (u + 2 ^ (r - 1))) % (2 ^ (r + 1)) := by
        conv_rhs => rw [hdiv_eq]
        exact (hmod_add_2r_sq u' _).symm
      rw [hshift_sq u (hodd_S u hu)] at hsq_eq
      have hu'_mem : u' ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ h2r_pos), ?_⟩
        have h1 := Nat.mod_mod_of_dvd (u' * u') (show 2 ^ r ∣ 2 ^ (r + 1) by rw [h2rp1_eq]; exact ⟨2, by ring⟩)
        have h2 := Nat.mod_mod_of_dvd (u * u + 2 ^ r) (show 2 ^ r ∣ 2 ^ (r + 1) by rw [h2rp1_eq]; exact ⟨2, by ring⟩)
        rw [hsq_eq] at h1
        rw [← h1, h2, Nat.add_mod_right]
        exact (Finset.mem_filter.mp hu).2
      exact ⟨hu'_mem, hsq_eq⟩
    have hgood_eq_bad : Sgood.card = Sbad.card := by
      refine Finset.card_bij (fun u _ => (u + 2 ^ (r - 1)) % (2 ^ r)) ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huS, huGood⟩
        obtain ⟨hu'S, hu'sq⟩ := hshift_mod u huS
        rw [Finset.mem_filter]
        refine ⟨hu'S, ?_⟩
        rw [hu'sq]
        intro hbad
        have h1 : ((u * u) % (2 ^ (r + 1)) + 2 ^ r) % (2 ^ (r + 1)) =
            (u * u + 2 ^ r) % (2 ^ (r + 1)) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [← h1, huGood] at hbad
        have hc_lt : c % (2 ^ (r + 1)) < 2 ^ (r + 1) := Nat.mod_lt c (by positivity)
        by_cases hlt : c % (2 ^ (r + 1)) + 2 ^ r < 2 ^ (r + 1)
        · rw [Nat.mod_eq_of_lt hlt] at hbad; omega
        · have hsub : (c % (2 ^ (r + 1)) + 2 ^ r) % (2 ^ (r + 1)) =
              c % (2 ^ (r + 1)) + 2 ^ r - 2 ^ (r + 1) := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hbad; omega
      · intro u₁ hu₁ u₂ hu₂ heq
        have hlt1 : u₁ < 2 ^ r := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).1
        have hlt2 : u₂ < 2 ^ r := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).1
        have hcongr : (u₁ + 2 ^ (r - 1)) % (2 ^ r) = (u₂ + 2 ^ (r - 1)) % (2 ^ r) := heq
        have h1 : (u₁ + 2 ^ (r - 1) + 2 ^ (r - 1)) % (2 ^ r) =
            (u₂ + 2 ^ (r - 1) + 2 ^ (r - 1)) % (2 ^ r) := by
          rw [Nat.add_mod, hcongr, ← Nat.add_mod]
        have hsum1 : u₁ + 2 ^ (r - 1) + 2 ^ (r - 1) = u₁ + 2 ^ r := by omega
        have hsum2 : u₂ + 2 ^ (r - 1) + 2 ^ (r - 1) = u₂ + 2 ^ r := by omega
        rw [hsum1, hsum2, Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
        exact h1
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvS, hvBad⟩
        set u := (v + 2 ^ (r - 1)) % (2 ^ r)
        obtain ⟨huS, husq⟩ := hshift_mod v hvS
        have hv_mod : (v * v) % (2 ^ r) = c % (2 ^ r) := (Finset.mem_filter.mp hvS).2
        have hv_cases : (v * v) % (2 ^ (r + 1)) = c % (2 ^ (r + 1)) ∨
            (v * v) % (2 ^ (r + 1)) = (c % (2 ^ (r + 1)) + 2 ^ r) % (2 ^ (r + 1)) := by
          have hdvd : 2 ^ r ∣ 2 ^ (r + 1) := by rw [h2rp1_eq]; exact ⟨2, by ring⟩
          have hv1 := Nat.mod_mod_of_dvd (v * v) hdvd
          have hc1 := Nat.mod_mod_of_dvd c hdvd
          rw [hv_mod, ← hc1] at hv1
          have hltv : (v * v) % (2 ^ (r + 1)) < 2 * 2 ^ r := by
            rw [← h2rp1_eq]; exact Nat.mod_lt _ (by positivity)
          have hltc : c % (2 ^ (r + 1)) < 2 * 2 ^ r := by
            rw [← h2rp1_eq]; exact Nat.mod_lt _ (by positivity)
          set av := (v * v) % (2 ^ (r + 1))
          set ac := c % (2 ^ (r + 1))
          by_cases hlt1 : ac < 2 ^ r
          · by_cases hlt2 : av < 2 ^ r
            · left; rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1] at hv1; exact hv1
            · right
              have hav_sub : av % (2 ^ r) = av - 2 ^ r := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hav_sub, Nat.mod_eq_of_lt hlt1] at hv1
              rw [Nat.mod_eq_of_lt (by omega)]; omega
          · by_cases hlt2 : av < 2 ^ r
            · right
              have hac_sub : ac % (2 ^ r) = ac - 2 ^ r := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [Nat.mod_eq_of_lt hlt2, hac_sub] at hv1
              have hmod_ac : (ac + 2 ^ r) % (2 ^ (r + 1)) = ac - 2 ^ r := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              rw [hmod_ac]; exact hv1
            · left
              have hav_sub : av % (2 ^ r) = av - 2 ^ r := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              have hac_sub : ac % (2 ^ r) = ac - 2 ^ r := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hav_sub, hac_sub] at hv1; omega
        have hv_alt : (v * v) % (2 ^ (r + 1)) = (c % (2 ^ (r + 1)) + 2 ^ r) % (2 ^ (r + 1)) :=
          hv_cases.resolve_left hvBad
        have hu_good : (u * u) % (2 ^ (r + 1)) = c % (2 ^ (r + 1)) := by
          rw [husq]
          calc (v * v + 2 ^ r) % (2 ^ (r + 1))
              = ((v * v) % (2 ^ (r + 1)) + 2 ^ r) % (2 ^ (r + 1)) := by
                simp only [Nat.add_mod, Nat.mod_mod]
            _ = ((c % (2 ^ (r + 1)) + 2 ^ r) % (2 ^ (r + 1)) + 2 ^ r) % (2 ^ (r + 1)) := by
                rw [hv_alt]
            _ = (c % (2 ^ (r + 1)) + 2 ^ r + 2 ^ r) % (2 ^ (r + 1)) := by
                simp only [Nat.add_mod, Nat.mod_mod]
            _ = (c % (2 ^ (r + 1)) + 2 ^ (r + 1)) % (2 ^ (r + 1)) := by
                congr 1; omega
            _ = c % (2 ^ (r + 1)) := by rw [Nat.add_mod_right, Nat.mod_mod]
        have hu_back : (u + 2 ^ (r - 1)) % (2 ^ r) = v := by
          have hv_lt : v < 2 ^ r := Finset.mem_range.mp (Finset.mem_filter.mp hvS).1
          dsimp only [u]
          have hadd1 : ((v + 2 ^ (r - 1)) % 2 ^ r + 2 ^ (r - 1)) % 2 ^ r =
              (v + 2 ^ (r - 1) + 2 ^ (r - 1)) % 2 ^ r := by simp only [Nat.add_mod, Nat.mod_mod]
          rw [hadd1]
          have : v + 2 ^ (r - 1) + 2 ^ (r - 1) = v + 2 ^ r := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
        exact ⟨u, Finset.mem_filter.mpr ⟨huS, hu_good⟩, hu_back⟩
    have hSgood_card : Sgood.card = 2 := by
      have hpart : Sgood.card + Sbad.card = S.card :=
        Finset.card_filter_add_card_filter_not _
      omega
    -- Step 3: Bijection `Sgood × {0, 1} ↔ T` via `(u, t) ↦ u + t * 2^r`
    have hbij : T.card = (Sgood ×ˢ Finset.range 2).card := by
      symm
      refine Finset.card_bij (fun p _ => p.1 + p.2 * 2 ^ r) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨huGood, ht⟩
        rcases Finset.mem_filter.mp huGood with ⟨huS, husq⟩
        have hu_lt : p.1 < 2 ^ r := Finset.mem_range.mp (Finset.mem_filter.mp huS).1
        have ht_lt : p.2 < 2 := Finset.mem_range.mp ht
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr (by rw [h2rp1_eq]; nlinarith), ?_⟩
        rw [hmod_add_2r_sq, husq]
      · intro p₁ hp₁ p₂ hp₂ heq
        have hu1_lt : p₁.1 < 2 ^ r :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).1).1
        have hu2_lt : p₂.1 < 2 ^ r :=
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).1).1
        have hmod : (p₁.1 + p₁.2 * 2 ^ r) % (2 ^ r) = (p₂.1 + p₂.2 * 2 ^ r) % (2 ^ r) :=
          congrArg (· % (2 ^ r)) heq
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt hu1_lt, Nat.mod_eq_of_lt hu2_lt] at hmod
        have h2 : p₁.2 * 2 ^ r = p₂.2 * 2 ^ r := by omega
        have ht_eq : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_right h2r_pos h2
        exact Prod.ext hmod ht_eq
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hv_lt, hv_sq⟩
        have hv_lt' : v < 2 * 2 ^ r := by rw [← h2rp1_eq]; exact Finset.mem_range.mp hv_lt
        set u := v % (2 ^ r)
        set t := v / (2 ^ r)
        have hvt : u + t * 2 ^ r = v := by
          dsimp only [u, t]; rw [mul_comm]; exact Nat.mod_add_div v (2 ^ r)
        have ht_lt : t < 2 := by dsimp only [t]; exact Nat.div_lt_of_lt_mul (by linarith)
        have hu_sq2 : (u * u) % (2 ^ (r + 1)) = c % (2 ^ (r + 1)) := by
          rw [← hmod_add_2r_sq u t, hvt, hv_sq]
        have hu_sq1 : (u * u) % (2 ^ r) = c % (2 ^ r) := by
          have hdvd : 2 ^ r ∣ 2 ^ (r + 1) := by rw [h2rp1_eq]; exact ⟨2, by ring⟩
          have h1 := Nat.mod_mod_of_dvd (u * u) hdvd
          have h2 := Nat.mod_mod_of_dvd c hdvd
          rw [hu_sq2] at h1; rw [← h1, h2]
        have hu_good : u ∈ Sgood :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h2r_pos), hu_sq1⟩, hu_sq2⟩
        exact ⟨(u, t), Finset.mem_product.mpr ⟨hu_good, Finset.mem_range.mpr ht_lt⟩, hvt⟩
    rw [hbij, Finset.card_product, hSgood_card, Finset.card_range]

/-- Valid primary `w` residues mod `M = 4^k * 2^r` matching the 2-adic Hensel congruences
`Im(w * z₁) ≡ 4^k (mod 8 * 4^k)` and `Im(w * z₂) ≡ 4^k (mod 8 * 4^k)`. -/
def validWMod2 (k r : ℕ) (z₁ z₂ : GaussianInt) : Finset (ℕ × ℕ) :=
  let M : ℕ := 4 ^ k * 2 ^ r
  let Qk : ℤ := 8 * (4 ^ k : ℤ)
  ((Finset.range M) ×ˢ (Finset.range M)).filter (fun w =>
    ((w.1 % 4 = 1 ∧ w.2 % 4 = 0) ∨ (w.1 % 4 = 3 ∧ w.2 % 4 = 2)) ∧
    (((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % Qk = (4 ^ k : ℤ)) ∧
    (((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % Qk = (4 ^ k : ℤ)))

/-- Number of square roots `u ∈ [0, 2^r)` of `(y mod (4^k * 2^r)) / 4^k` modulo `2^r`. -/
def sqCount2 (k r : ℕ) (y : ℤ) : ℕ :=
  let M : ℤ := (4 ^ k : ℤ) * (2 ^ r : ℤ)
  let c : ℕ := ((y % M) / (4 ^ k : ℤ)).toNat
  ((Finset.range (2 ^ r)).filter (fun u => (u * u) % (2 ^ r) = c % (2 ^ r))).card

lemma sqCount2_eq_four_of_mod {k r : ℕ} (hr : 3 ≤ r) {y : ℤ}
    (hy : y % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ)) :
    sqCount2 k r y = 4 := by
  unfold sqCount2
  set M : ℤ := (4 ^ k : ℤ) * (2 ^ r : ℤ)
  have h4pos : (0 : ℤ) < (4 ^ k : ℤ) := by positivity
  have hMpos : (0 : ℤ) < M := by dsimp only [M]; positivity
  have h8_dvd_2r : (8 : ℤ) ∣ (2 ^ r : ℤ) := by
    have : (2 ^ r : ℤ) = (2 ^ 3 : ℤ) * (2 ^ (r - 3) : ℤ) := by
      rw [← pow_add, Nat.add_sub_of_le hr]
    rw [this]; exact ⟨(2 ^ (r - 3) : ℤ), by norm_num⟩
  have hQk_dvd_M : (8 * (4 ^ k : ℤ)) ∣ M := by
    rcases h8_dvd_2r with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    dsimp only [M]; rw [ht]; ring
  have hrem_mod : (y % M) % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) := by
    rw [Int.emod_emod_of_dvd y hQk_dvd_M, hy]
  have hrem_nn : 0 ≤ y % M := Int.emod_nonneg y hMpos.ne'
  have h4_dvd_rem : (4 ^ k : ℤ) ∣ (y % M) := by
    have hdiv := Int.emod_add_mul_ediv (y % M) (8 * (4 ^ k : ℤ))
    rw [hrem_mod] at hdiv
    refine ⟨1 + 8 * ((y % M) / (8 * (4 ^ k : ℤ))), ?_⟩
    linarith
  set cZ : ℤ := (y % M) / (4 ^ k : ℤ)
  have hcZ_nn : 0 ≤ cZ := Int.ediv_nonneg hrem_nn h4pos.le
  have hcZ_eq : (4 ^ k : ℤ) * cZ = y % M := Int.mul_ediv_cancel' h4_dvd_rem
  have hcZ_mod8 : cZ % 8 = 1 := by
    have h1 : ((4 ^ k : ℤ) * cZ) % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) * (cZ % 8) := by
      set q8 : ℤ := cZ / 8
      set r8 : ℤ := cZ % 8
      have hdiv8 : cZ = 8 * q8 + r8 := by dsimp only [q8, r8]; omega
      have hrew : (4 ^ k : ℤ) * cZ = (4 ^ k : ℤ) * r8 + (8 * (4 ^ k : ℤ)) * q8 := by
        rw [hdiv8]; ring
      rw [hrew, Int.add_mul_emod_self_left]
      have hr8 : 0 ≤ r8 ∧ r8 < 8 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
      exact Int.emod_eq_of_lt (by nlinarith) (by nlinarith)
    rw [hcZ_eq, hrem_mod] at h1
    have h2 : (4 ^ k : ℤ) * (cZ % 8) = (4 ^ k : ℤ) * 1 := by linarith
    exact mul_left_cancel₀ h4pos.ne' h2
  have hc_nat_mod8 : cZ.toNat % 8 = 1 := by
    have h1 : (cZ.toNat : ℤ) = cZ := Int.toNat_of_nonneg hcZ_nn
    omega
  exact card_sq_mod_pow2_eq_four hr hc_nat_mod8

/-- Exact 2-adic density equality: for every `k ≥ 0`, `r ≥ 3`, and any `z₁, z₂`,
`S₁(2-adic) = 4 * S₀(2-adic)` and `S₂(2-adic) = 16 * S₀(2-adic)` identically! -/
theorem twoAdic_local_counts_eq (k r : ℕ) (hr : 3 ≤ r) (z₁ z₂ : GaussianInt) :
    (∑ w ∈ validWMod2 k r z₁ z₂,
        sqCount2 k r ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re)) =
      4 * (validWMod2 k r z₁ z₂).card ∧
    (∑ w ∈ validWMod2 k r z₁ z₂,
        sqCount2 k r ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) *
        sqCount2 k r ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re)) =
      16 * (validWMod2 k r z₁ z₂).card := by
  constructor
  · have h1 : ∀ w ∈ validWMod2 k r z₁ z₂,
        sqCount2 k r ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) = 4 := by
      intro w hw
      exact sqCount2_eq_four_of_mod hr (Finset.mem_filter.mp hw).2.2.1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]
  · have h2 : ∀ w ∈ validWMod2 k r z₁ z₂,
        sqCount2 k r ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) *
        sqCount2 k r ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) = 16 := by
      intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      rw [sqCount2_eq_four_of_mod hr hw'.2.1, sqCount2_eq_four_of_mod hr hw'.2.2]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The valid primary `w` count scales purely by `(2^(r - 3))^2` for all `r ≥ 3`,
so the normalized 2-adic density depends only on `(z₁, z₂) mod (8 * 4^k)`! -/
theorem card_validWMod2_scale (k r : ℕ) (hr : 3 ≤ r) (z₁ z₂ : GaussianInt) :
    (validWMod2 k r z₁ z₂).card = (2 ^ (r - 3)) ^ 2 * (validWMod2 k 3 z₁ z₂).card := by
  set Q : ℕ := 8 * 4 ^ k
  set L : ℕ := 2 ^ (r - 3)
  have hM_eq : 4 ^ k * 2 ^ r = Q * L := by
    dsimp only [Q, L]
    have h2 : 2 ^ r = 8 * 2 ^ (r - 3) := by
      have : 2 ^ r = 2 ^ 3 * 2 ^ (r - 3) := by rw [← pow_add, Nat.add_sub_of_le hr]
      rw [this]; norm_num
    rw [h2]; ring
  have hQ_eq : 4 ^ k * 2 ^ 3 = Q := by dsimp only [Q]; ring
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have h4_dvd_Q : 4 ∣ Q := by dsimp only [Q]; exact ⟨2 * 4 ^ k, by ring⟩
  have hbij : (validWMod2 k r z₁ z₂).card =
      ((validWMod2 k 3 z₁ z₂) ×ˢ ((Finset.range L) ×ˢ (Finset.range L))).card := by
    symm
    refine Finset.card_bij (fun p _ => (p.1.1 + p.2.1 * Q, p.1.2 + p.2.2 * Q)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hw3, ht⟩
      rcases Finset.mem_product.mp ht with ⟨ht1, ht2⟩
      rcases Finset.mem_filter.mp hw3 with ⟨hw_rng, hprim, him1, him2⟩
      rcases Finset.mem_product.mp hw_rng with ⟨hw1_lt, hw2_lt⟩
      rw [hQ_eq] at hw1_lt hw2_lt
      have hw1_lt' : p.1.1 < Q := Finset.mem_range.mp hw1_lt
      have hw2_lt' : p.1.2 < Q := Finset.mem_range.mp hw2_lt
      have ht1_lt : p.2.1 < L := Finset.mem_range.mp ht1
      have ht2_lt : p.2.2 < L := Finset.mem_range.mp ht2
      unfold validWMod2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by rw [hM_eq]; nlinarith),
        Finset.mem_range.mpr (by rw [hM_eq]; nlinarith)⟩, ?_, ?_, ?_⟩
      · have hmod4_1 : (p.1.1 + p.2.1 * Q) % 4 = p.1.1 % 4 := by
          rcases h4_dvd_Q with ⟨q4, hq4⟩
          rw [hq4]; have : p.1.1 + p.2.1 * (4 * q4) = p.1.1 + 4 * (p.2.1 * q4) := by ring
          rw [this, Nat.add_mul_mod_self_left]
        have hmod4_2 : (p.1.2 + p.2.2 * Q) % 4 = p.1.2 % 4 := by
          rcases h4_dvd_Q with ⟨q4, hq4⟩
          rw [hq4]; have : p.1.2 + p.2.2 * (4 * q4) = p.1.2 + 4 * (p.2.2 * q4) := by ring
          rw [this, Nat.add_mul_mod_self_left]
        rw [hmod4_1, hmod4_2]; exact hprim
      · have hrew : (((p.1.1 + p.2.1 * Q : ℕ) : ℤ) * z₁.im +
            ((p.1.2 + p.2.2 * Q : ℕ) : ℤ) * z₁.re) =
            ((p.1.1 : ℤ) * z₁.im + (p.1.2 : ℤ) * z₁.re) +
            (8 * (4 ^ k : ℤ)) * ((p.2.1 : ℤ) * z₁.im + (p.2.2 : ℤ) * z₁.re) := by
          dsimp only [Q]; push_cast; ring
        rw [hrew, Int.add_mul_emod_self_left]; exact him1
      · have hrew : (((p.1.1 + p.2.1 * Q : ℕ) : ℤ) * z₂.im +
            ((p.1.2 + p.2.2 * Q : ℕ) : ℤ) * z₂.re) =
            ((p.1.1 : ℤ) * z₂.im + (p.1.2 : ℤ) * z₂.re) +
            (8 * (4 ^ k : ℤ)) * ((p.2.1 : ℤ) * z₂.im + (p.2.2 : ℤ) * z₂.re) := by
          dsimp only [Q]; push_cast; ring
        rw [hrew, Int.add_mul_emod_self_left]; exact him2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have hp1_lt := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).1
      have hp2_lt := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).1
      rw [hQ_eq] at hp1_lt hp2_lt
      have hw11 : p₁.1.1 < Q := Finset.mem_range.mp hp1_lt.1
      have hw12 : p₁.1.2 < Q := Finset.mem_range.mp hp1_lt.2
      have hw21 : p₂.1.1 < Q := Finset.mem_range.mp hp2_lt.1
      have hw22 : p₂.1.2 < Q := Finset.mem_range.mp hp2_lt.2
      have hm1 : p₁.1.1 = p₂.1.1 := by
        have := congrArg (· % Q) h1
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
             Nat.mod_eq_of_lt hw11, Nat.mod_eq_of_lt hw21] at this
      have hm2 : p₁.1.2 = p₂.1.2 := by
        have := congrArg (· % Q) h2
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
             Nat.mod_eq_of_lt hw12, Nat.mod_eq_of_lt hw22] at this
      have ht1 : p₁.2.1 = p₂.2.1 := Nat.eq_of_mul_eq_mul_right hQ_pos (by omega)
      have ht2 : p₁.2.2 = p₂.2.2 := Nat.eq_of_mul_eq_mul_right hQ_pos (by omega)
      exact Prod.ext (Prod.ext hm1 hm2) (Prod.ext ht1 ht2)
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw_rng, hprim, him1, him2⟩
      rcases Finset.mem_product.mp hw_rng with ⟨hw1_lt, hw2_lt⟩
      rw [hM_eq] at hw1_lt hw2_lt
      have hw1_lt' : w.1 < Q * L := Finset.mem_range.mp hw1_lt
      have hw2_lt' : w.2 < Q * L := Finset.mem_range.mp hw2_lt
      set u₁ := w.1 % Q; set t₁ := w.1 / Q
      set u₂ := w.2 % Q; set t₂ := w.2 / Q
      have heq1 : u₁ + t₁ * Q = w.1 := by dsimp only [u₁, t₁]; rw [mul_comm]; exact Nat.mod_add_div _ _
      have heq2 : u₂ + t₂ * Q = w.2 := by dsimp only [u₂, t₂]; rw [mul_comm]; exact Nat.mod_add_div _ _
      have ht1_lt : t₁ < L := by dsimp only [t₁]; exact Nat.div_lt_of_lt_mul (by linarith)
      have ht2_lt : t₂ < L := by dsimp only [t₂]; exact Nat.div_lt_of_lt_mul (by linarith)
      have hprim' : (u₁ % 4 = 1 ∧ u₂ % 4 = 0) ∨ (u₁ % 4 = 3 ∧ u₂ % 4 = 2) := by
        have hmod4_1 : u₁ % 4 = w.1 % 4 := by dsimp only [u₁]; exact Nat.mod_mod_of_dvd w.1 h4_dvd_Q
        have hmod4_2 : u₂ % 4 = w.2 % 4 := by dsimp only [u₂]; exact Nat.mod_mod_of_dvd w.2 h4_dvd_Q
        rw [hmod4_1, hmod4_2]; exact hprim
      have him1' : ((u₁ : ℤ) * z₁.im + (u₂ : ℤ) * z₁.re) % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) := by
        have hrew : ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) =
            ((u₁ : ℤ) * z₁.im + (u₂ : ℤ) * z₁.re) +
            (8 * (4 ^ k : ℤ)) * ((t₁ : ℤ) * z₁.im + (t₂ : ℤ) * z₁.re) := by
          rw [← heq1, ← heq2]; dsimp only [Q]; push_cast; ring
        calc ((u₁ : ℤ) * z₁.im + (u₂ : ℤ) * z₁.re) % (8 * (4 ^ k : ℤ))
            = (((u₁ : ℤ) * z₁.im + (u₂ : ℤ) * z₁.re) +
                (8 * (4 ^ k : ℤ)) * ((t₁ : ℤ) * z₁.im + (t₂ : ℤ) * z₁.re)) % (8 * (4 ^ k : ℤ)) :=
              (Int.add_mul_emod_self_left _ _ _).symm
          _ = ((w.1 : ℤ) * z₁.im + (w.2 : ℤ) * z₁.re) % (8 * (4 ^ k : ℤ)) := by rw [← hrew]
          _ = (4 ^ k : ℤ) := him1
      have him2' : ((u₁ : ℤ) * z₂.im + (u₂ : ℤ) * z₂.re) % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) := by
        have hrew : ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) =
            ((u₁ : ℤ) * z₂.im + (u₂ : ℤ) * z₂.re) +
            (8 * (4 ^ k : ℤ)) * ((t₁ : ℤ) * z₂.im + (t₂ : ℤ) * z₂.re) := by
          rw [← heq1, ← heq2]; dsimp only [Q]; push_cast; ring
        calc ((u₁ : ℤ) * z₂.im + (u₂ : ℤ) * z₂.re) % (8 * (4 ^ k : ℤ))
            = (((u₁ : ℤ) * z₂.im + (u₂ : ℤ) * z₂.re) +
                (8 * (4 ^ k : ℤ)) * ((t₁ : ℤ) * z₂.im + (t₂ : ℤ) * z₂.re)) % (8 * (4 ^ k : ℤ)) :=
              (Int.add_mul_emod_self_left _ _ _).symm
          _ = ((w.1 : ℤ) * z₂.im + (w.2 : ℤ) * z₂.re) % (8 * (4 ^ k : ℤ)) := by rw [← hrew]
          _ = (4 ^ k : ℤ) := him2
      refine ⟨((u₁, u₂), (t₁, t₂)), Finset.mem_product.mpr ⟨?_,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht1_lt, Finset.mem_range.mpr ht2_lt⟩⟩,
        Prod.ext heq1 heq2⟩
      unfold validWMod2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by rw [hQ_eq]; exact Nat.mod_lt _ hQ_pos),
        Finset.mem_range.mpr (by rw [hQ_eq]; exact Nat.mod_lt _ hQ_pos)⟩, hprim', him1', him2'⟩
  rw [hbij, Finset.card_product, Finset.card_product, Finset.card_range]
  ring

/-! ### Section 2: Exact Odd-Prime Local Dispersion Identities -/

/-- Predicate that a pair `(a, b)` in `ZMod (p^e)` is primitive mod `p` (not both divisible by `p`). -/
def isPrimModP (p e : ℕ) (w : ZMod (p ^ e) × ZMod (p ^ e)) : Prop :=
  ¬ (p ∣ w.1.val ∧ p ∣ w.2.val)

/-- Gaussian product `(w * z)` reduced in `ZMod (p^e) × ZMod (p^e)`. -/
def gMulModP (p e : ℕ) (w : ZMod (p ^ e) × ZMod (p ^ e)) (z : GaussianInt) :
    ZMod (p ^ e) × ZMod (p ^ e) :=
  (w.1 * (z.re : ZMod (p ^ e)) - w.2 * (z.im : ZMod (p ^ e)),
   w.1 * (z.im : ZMod (p ^ e)) + w.2 * (z.re : ZMod (p ^ e)))

/-- Valid `w ∈ (ZMod (p^e))^2` for `(z₁, z₂)` with `[NeZero (p^e)]`:
`w`, `w * z₁`, and `w * z₂` are all primitive mod `p`. -/
noncomputable def validWModP' (p e : ℕ) [NeZero (p ^ e)] (z₁ z₂ : GaussianInt) :
    Finset (ZMod (p ^ e) × ZMod (p ^ e)) :=
  Finset.univ.filter (fun w =>
    isPrimModP p e w ∧ isPrimModP p e (gMulModP p e w z₁) ∧ isPrimModP p e (gMulModP p e w z₂))

/-- Valid `w ∈ (ZMod (p^e))^2` for a single `z`: both `w` and `w * z` are primitive mod `p`. -/
noncomputable def validWModPOne (p e : ℕ) [NeZero (p ^ e)] (z : GaussianInt) :
    Finset (ZMod (p ^ e) × ZMod (p ^ e)) :=
  Finset.univ.filter (fun w => isPrimModP p e w ∧ isPrimModP p e (gMulModP p e w z))

/-- Number of square roots `u ∈ ZMod q` of `c ∈ ZMod q`. -/
noncomputable def sqCountMod (q : ℕ) [NeZero q] (c : ZMod q) : ℕ :=
  (Finset.univ.filter (fun u : ZMod q => u * u = c)).card

/-- Local `S₀(p^e)` count. -/
noncomputable def localS0 (p e : ℕ) [NeZero (p ^ e)] (z₁ z₂ : GaussianInt) : ℤ :=
  (validWModP' p e z₁ z₂).card

/-- Local `S₁a(p^e)` sum (square in `z₁`, smooth in `z₂`). -/
noncomputable def localS1a (p e : ℕ) [NeZero (p ^ e)] (z₁ z₂ : GaussianInt) : ℤ :=
  ∑ w ∈ validWModP' p e z₁ z₂, (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ)

/-- Local `S₁b(p^e)` sum (smooth in `z₁`, square in `z₂`). -/
noncomputable def localS1b (p e : ℕ) [NeZero (p ^ e)] (z₁ z₂ : GaussianInt) : ℤ :=
  ∑ w ∈ validWModP' p e z₁ z₂, (sqCountMod (p ^ e) (gMulModP p e w z₂).2 : ℤ)

/-- Local `S₂(p^e)` sum (squares in both `z₁` and `z₂`). -/
noncomputable def localS2 (p e : ℕ) [NeZero (p ^ e)] (z₁ z₂ : GaussianInt) : ℤ :=
  ∑ w ∈ validWModP' p e z₁ z₂,
    (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) *
    (sqCountMod (p ^ e) (gMulModP p e w z₂).2 : ℤ)

lemma p_dvd_zmod_val_iff {p e : ℕ} (he : 1 ≤ e) [NeZero (p ^ e)] (x : ZMod (p ^ e)) :
    p ∣ x.val ↔ (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) x = 0) := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have hcast : ZMod.castHom hdvd (ZMod p) x = (x.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.castHom_apply, ZMod.cast_natCast hdvd]
  rw [hcast, ZMod.natCast_eq_zero_iff]

/-- Exact odd-prime Hensel square-root count on units of `ZMod (p^e)`:
for odd prime `p`, `e ≥ 1`, and any unit `c ∈ ZMod (p^e)` (`¬ p ∣ c.val`),
`sqCountMod (p^e) c = (1 + jacobiSym c.val p).toNat`. -/
lemma sqCountMod_unit_eq_one_add_jacobi {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    [NeZero (p ^ e)] {c : ZMod (p ^ e)} (hc : ¬ p ∣ c.val) :
    (sqCountMod (p ^ e) c : ℤ) = 1 + jacobiSym (c.val : ℤ) p := by
  have : Fact p.Prime := ⟨hp⟩
  -- Induct on `e ≥ 1` with `NeZero (p ^ e)` generalized so dependent instances match!
  suffices hgen : ∀ (n : ℕ), 1 ≤ n → ∀ [NeZero (p ^ n)] (c : ZMod (p ^ n)), ¬ p ∣ c.val →
      (sqCountMod (p ^ n) c : ℤ) = 1 + jacobiSym (c.val : ℤ) p from hgen e he c hc
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro inst c hc
    have hpow1 : p ^ 1 = p := pow_one p
    -- Transport `ZMod (p ^ 1)` to `ZMod p` cleanly via `ZMod.castHom`? Or `subst`!
    -- Even cleaner: prove directly over `ZMod (p ^ 1)` using `e1 : ZMod (p ^ 1) ≃+* ZMod p`!
    let e1 : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
    set c' : ZMod p := e1 c
    have hc'_val : c'.val = c.val := by
      dsimp only [c', e1]
      have h1 : (ZMod.ringEquivCongr (pow_one p) c).val = c.val % p := by
        conv_lhs => rw [← ZMod.natCast_zmod_val c]
        rw [map_natCast, ZMod.val_natCast]
      have hlt : c.val < p := lt_of_lt_of_eq (ZMod.val_lt c) (pow_one p)
      rw [h1, Nat.mod_eq_of_lt hlt]
    have hcard_eq : sqCountMod (p ^ 1) c = sqCountMod p c' := by
      unfold sqCountMod
      refine Finset.card_bij (fun u _ => e1 u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [← map_mul, (Finset.mem_filter.mp hu).2]⟩
      · intro u₁ _ u₂ _ h; exact e1.injective h
      · intro v hv
        refine ⟨e1.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e1.apply_symm_apply v⟩
        apply e1.injective; rw [map_mul, e1.apply_symm_apply]; exact (Finset.mem_filter.mp hv).2
    rw [hcard_eq, ← hc'_val]
    have hc' : ¬ p ∣ c'.val := by rwa [hc'_val]
    have hc_ne0 : c' ≠ 0 := by intro h0; rw [h0] at hc'; exact hc' (by simp)
    have hleg : jacobiSym (c'.val : ℤ) p = legendreSym p (c'.val : ℤ) :=
      (jacobiSym.legendreSym.to_jacobiSym p (c'.val : ℤ)).symm
    rw [hleg]
    have hcast : ((c'.val : ℤ) : ZMod p) = c' := by simp
    by_cases hsq : IsSquare c'
    · rcases hsq with ⟨r, hr⟩
      have hr_ne0 : r ≠ 0 := by intro h0; subst h0; simp at hr; exact hc_ne0 hr
      have hr_ne_neg : r ≠ -r := by
        intro h
        have h2r : (2 : ZMod p) * r = 0 := by
          have : r + r = 0 := by
            calc r + r = r + -r := by nth_rw 2 [h]
              _ = 0 := add_neg_cancel r
          linear_combination this
        have h2_ne0 : (2 : ZMod p) ≠ 0 := by
          intro h20
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
          have hp3 : 3 ≤ p := by rcases hodd with ⟨m, hm⟩; have := hp.two_le; omega
          exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (by omega)
        exact hr_ne0 ((mul_eq_zero.mp h2r).resolve_left h2_ne0)
      have hfilt : (Finset.univ.filter (fun u : ZMod p => u * u = c')) = {r, -r} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hu
          have h0 : (u - r) * (u + r) = 0 := by linear_combination hu - hr.symm
          rcases mul_eq_zero.mp h0 with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h2
        · rintro (rfl | rfl)
          · exact hr.symm
          · rw [neg_mul_neg]; exact hr.symm
      have hleg1 : legendreSym p (c'.val : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff]
        · rw [hcast]; exact ⟨r, hr⟩
        · rw [hcast]; exact hc_ne0
      unfold sqCountMod
      rw [hfilt, Finset.card_pair hr_ne_neg, hleg1]; norm_num
    · have hfilt : (Finset.univ.filter (fun u : ZMod p => u * u = c')) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        exact hsq ⟨u, (Finset.mem_filter.mp hu).2.symm⟩
      have hlegm1 : legendreSym p (c'.val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff, hcast]; exact hsq
      unfold sqCountMod
      rw [hfilt, Finset.card_empty, hlegm1]; norm_num
  | succ e he ih =>
    intro inst c hc
    have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    have hdvd : p ^ e ∣ p ^ (e + 1) := ⟨p, by rw [pow_succ]⟩
    set proj : ZMod (p ^ (e + 1)) →+* ZMod (p ^ e) := ZMod.castHom hdvd (ZMod (p ^ e))
    set c₀ : ZMod (p ^ e) := proj c
    have hc₀_val : c₀.val = c.val % (p ^ e) := by
      dsimp only [c₀, proj]
      have h1 : ZMod.castHom hdvd (ZMod (p ^ e)) c = (c.val : ZMod (p ^ e)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val c]
        rw [ZMod.castHom_apply, ZMod.cast_natCast hdvd]
      rw [h1, ZMod.val_natCast]
    have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
    have hc₀_ndvd : ¬ p ∣ c₀.val := by
      rw [hc₀_val]
      intro hd
      have hmod := Nat.mod_mod_of_dvd c.val hp_dvd_pe
      have h0 : c.val % p = 0 := by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd hd
      exact hc (Nat.dvd_of_mod_eq_zero h0)
    have hjac_eq : jacobiSym (c.val : ℤ) p = jacobiSym (c₀.val : ℤ) p := by
      apply jacobiSym.mod_left'
      rw [hc₀_val]
      have hmod := Nat.mod_mod_of_dvd c.val hp_dvd_pe
      exact_mod_cast hmod.symm
    rw [hjac_eq, ← ih c₀ hc₀_ndvd]
    congr 1
    -- Show `sqCountMod (p^(e+1)) c = sqCountMod (p^e) c₀` via unique Hensel lift!
    unfold sqCountMod
    refine Finset.card_bij (fun u _ => proj u) ?_ ?_ ?_
    · intro u hu
      have hu2 : u * u = c := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [← map_mul, hu2]⟩
    · -- Injectivity: if `proj u₁ = proj u₂` and `u₁^2 = u₂^2 = c`, then `u₁ = u₂`!
      intro u₁ hu₁ u₂ hu₂ hproj
      have h1 : u₁ * u₁ = c := (Finset.mem_filter.mp hu₁).2
      have h2 : u₂ * u₂ = c := (Finset.mem_filter.mp hu₂).2
      have hdiff_mod : ((p ^ e : ℕ) : ℤ) ∣ (u₁.val : ℤ) - (u₂.val : ℤ) := by
        have hv1 : (proj u₁).val = u₁.val % (p ^ e) := by
          dsimp only [proj]
          have h : ZMod.castHom hdvd (ZMod (p ^ e)) u₁ = (u₁.val : ZMod (p ^ e)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val u₁]
            rw [ZMod.castHom_apply, ZMod.cast_natCast hdvd]
          rw [h, ZMod.val_natCast]
        have hv2 : (proj u₂).val = u₂.val % (p ^ e) := by
          dsimp only [proj]
          have h : ZMod.castHom hdvd (ZMod (p ^ e)) u₂ = (u₂.val : ZMod (p ^ e)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val u₂]
            rw [ZMod.castHom_apply, ZMod.cast_natCast hdvd]
          rw [h, ZMod.val_natCast]
        have hveq : u₁.val % (p ^ e) = u₂.val % (p ^ e) := by rw [← hv1, ← hv2, hproj]
        exact Int.ModEq.dvd (by change ((u₂.val : ℤ) % ((p ^ e : ℕ) : ℤ)) = ((u₁.val : ℤ) % ((p ^ e : ℕ) : ℤ)); exact_mod_cast hveq.symm)
      rcases hdiff_mod with ⟨t, ht⟩
      have hsq_dvd : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((u₁.val : ℤ) ^ 2 - (u₂.val : ℤ) ^ 2) := by
        have h12 : u₁ * u₁ = u₂ * u₂ := h1.trans h2.symm
        have hval := congrArg ZMod.val h12
        simp only [ZMod.val_mul] at hval
        have hmod : ((u₂.val * u₂.val : ℕ) : ℤ) % ((p ^ (e + 1) : ℕ) : ℤ) =
            ((u₁.val * u₁.val : ℕ) : ℤ) % ((p ^ (e + 1) : ℕ) : ℤ) := by exact_mod_cast hval.symm
        have hd := Int.ModEq.dvd hmod
        simpa [sq] using hd
      have hfac : (u₁.val : ℤ) ^ 2 - (u₂.val : ℤ) ^ 2 =
          ((u₁.val : ℤ) - (u₂.val : ℤ)) * ((u₁.val : ℤ) + (u₂.val : ℤ)) := by ring
      rw [hfac, ht] at hsq_dvd
      have hpe_pos : (0 : ℤ) < (p ^ e : ℤ) := by exact_mod_cast pow_pos hp.pos e
      have hp_dvd_prod : (p : ℤ) ∣ t * ((u₁.val : ℤ) + (u₂.val : ℤ)) := by
        rcases hsq_dvd with ⟨m, hm⟩
        refine ⟨m, ?_⟩
        push_cast [pow_succ] at hm
        have hrew : (p ^ e : ℤ) * (t * ((u₁.val : ℤ) + (u₂.val : ℤ))) =
            (p ^ e : ℤ) * ((p : ℤ) * m) := by linarith
        exact mul_left_cancel₀ hpe_pos.ne' hrew
      -- `p ∤ (u₁ + u₂)` because `u₁ ≡ u₂ (mod p)`, `p` is odd, and `p ∤ u₁`!
      have hp_ndvd_u1 : ¬ (p : ℤ) ∣ (u₁.val : ℤ) := by
        intro hpu
        have hpu' : p ∣ u₁.val := Int.natCast_dvd_natCast.mp hpu
        have hpu2 : p ∣ (u₁ * u₁).val := by
          rw [ZMod.val_mul]
          have hdvd_p : p ∣ p ^ (e + 1) := dvd_pow_self p (by omega)
          rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hdvd_p, ← Nat.dvd_iff_mod_eq_zero]
          exact dvd_mul_of_dvd_left hpu' _
        rw [h1] at hpu2; exact hc hpu2
      have hp_ndvd_sum : ¬ (p : ℤ) ∣ ((u₁.val : ℤ) + (u₂.val : ℤ)) := by
        intro hsum
        have hsub : (p : ℤ) ∣ ((u₁.val : ℤ) - (u₂.val : ℤ)) := by
          rw [ht]; exact dvd_mul_of_dvd_left (by exact_mod_cast hp_dvd_pe) t
        have h2u1 : (p : ℤ) ∣ (2 : ℤ) * (u₁.val : ℤ) := by
          have : (2 : ℤ) * (u₁.val : ℤ) = ((u₁.val : ℤ) + (u₂.val : ℤ)) + ((u₁.val : ℤ) - (u₂.val : ℤ)) := by ring
          rw [this]; exact dvd_add hsum hsub
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hp_int.dvd_or_dvd h2u1 with hp2 | hpu
        · have hd2 : p ∣ 2 := Int.natCast_dvd_natCast.mp hp2
          have hp3 : 3 ≤ p := by rcases hodd with ⟨m, hm⟩; have := hp.two_le; omega
          exact absurd (Nat.le_of_dvd (by norm_num) hd2) (by omega)
        · exact hp_ndvd_u1 hpu
      have hp_dvd_t : (p : ℤ) ∣ t :=
        ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_dvd_prod).resolve_right hp_ndvd_sum
      rcases hp_dvd_t with ⟨s, rfl⟩
      have hfull_dvd : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((u₁.val : ℤ) - (u₂.val : ℤ)) := by
        rw [ht]; refine ⟨s, ?_⟩; push_cast [pow_succ]; ring
      have hu1_lt : (u₁.val : ℤ) < ((p ^ (e + 1) : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt u₁
      have hu2_lt : (u₂.val : ℤ) < ((p ^ (e + 1) : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt u₂
      have hval_eq : u₁.val = u₂.val := by
        rcases hfull_dvd with ⟨m, hm⟩
        have hm0 : m = 0 := by nlinarith
        rw [hm0, mul_zero] at hm
        exact_mod_cast (show (u₁.val : ℤ) = (u₂.val : ℤ) by linarith)
      exact ZMod.val_injective _ hval_eq
    · -- Surjectivity: every `u₀ ∈ ZMod (p^e)` with `u₀^2 = c₀` lifts to `u ∈ ZMod (p^(e+1))` with `u^2 = c`!
      intro u₀ hu₀
      have hu₀_sq : u₀ * u₀ = c₀ := (Finset.mem_filter.mp hu₀).2
      -- Lift `u₀` to `a := u₀.val : ℕ`, then `p^e ∣ (c.val - a^2)`.
      set a : ℕ := u₀.val
      have ha_sq_mod : (a * a) % (p ^ e) = c.val % (p ^ e) := by
        have h1 : ((a * a : ℕ) : ZMod (p ^ e)) = c₀ := by
          push_cast; simp only [a, ZMod.natCast_zmod_val]; exact hu₀_sq
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast, hc₀_val] at h2; exact h2
      have hpe_dvd : ((p ^ e : ℕ) : ℤ) ∣ ((c.val : ℤ) - (a : ℤ) ^ 2) := by
        have hmod : ((a * a : ℕ) : ℤ) % ((p ^ e : ℕ) : ℤ) = (c.val : ℤ) % ((p ^ e : ℕ) : ℤ) := by
          exact_mod_cast ha_sq_mod
        have hd := Int.ModEq.dvd hmod
        simpa [sq] using hd
      rcases hpe_dvd with ⟨d, hd⟩
      -- Solve `2 * a * t ≡ d (mod p)` in `ZMod p`!
      have ha_ndvd : ¬ p ∣ a := by
        intro hpa
        have h1 : p ∣ (a * a) % (p ^ e) := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hp_dvd_pe, ← Nat.dvd_iff_mod_eq_zero]
          exact dvd_mul_of_dvd_left hpa _
        rw [ha_sq_mod, ← hc₀_val] at h1
        exact hc₀_ndvd h1
      have h2a_ne0 : ((2 * a : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h2a
        rcases hp.dvd_mul.mp h2a with hp2 | hpa
        · have hp3 : 3 ≤ p := by rcases hodd with ⟨m, hm⟩; have := hp.two_le; omega
          exact absurd (Nat.le_of_dvd (by norm_num) hp2) (by omega)
        · exact ha_ndvd hpa
      set tZ : ZMod p := (d : ZMod p) * ((2 * a : ℕ) : ZMod p)⁻¹
      set u : ZMod (p ^ (e + 1)) := ((a + tZ.val * p ^ e : ℕ) : ZMod (p ^ (e + 1)))
      have hu_proj : proj u = u₀ := by
        dsimp only [u, proj]
        rw [ZMod.castHom_apply, ZMod.cast_natCast hdvd, Nat.cast_add, Nat.cast_mul,
            ZMod.natCast_self]
        simp [a]
      have hu_sq : u * u = c := by
        have ht_congr : ((2 * (a : ℤ) * (tZ.val : ℤ) - d : ℤ) : ZMod p) = 0 := by
          have h1 : ((tZ.val : ℤ) : ZMod p) = tZ := by simp
          push_cast [h1]
          dsimp only [tZ]
          have hmul : (2 : ZMod p) * (a : ZMod p) * ((d : ZMod p) * ((2 * a : ℕ) : ZMod p)⁻¹) =
              (d : ZMod p) * (((2 * a : ℕ) : ZMod p) * ((2 * a : ℕ) : ZMod p)⁻¹) := by
            push_cast; ring
          rw [hmul, mul_inv_cancel₀ h2a_ne0, mul_one, sub_self]
        have hp_dvd_diff : (p : ℤ) ∣ (2 * (a : ℤ) * (tZ.val : ℤ) - d) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using ht_congr)
        rcases hp_dvd_diff with ⟨k, hk⟩
        have hpe2 : (p ^ (e + 1) : ℤ) ∣ (p ^ e : ℤ) ^ 2 := by
          have : (p ^ e : ℤ) ^ 2 = (p ^ (e + 1) : ℤ) * (p ^ (e - 1) : ℤ) := by
            rw [← pow_mul, ← pow_add]
            congr 1; omega
          rw [this]; exact dvd_mul_right _ _
        rcases hpe2 with ⟨m, hm⟩
        have hfull : ((p ^ (e + 1) : ℕ) : ℤ) ∣
            (((a + tZ.val * p ^ e : ℕ) : ℤ) ^ 2 - (c.val : ℤ)) := by
          refine ⟨k + (tZ.val : ℤ) ^ 2 * m, ?_⟩
          have h1 : (((a + tZ.val * p ^ e : ℕ) : ℤ) ^ 2 - (c.val : ℤ)) =
              ((a : ℤ) ^ 2 - (c.val : ℤ)) + 2 * (a : ℤ) * (tZ.val : ℤ) * (p ^ e : ℤ) +
              (tZ.val : ℤ) ^ 2 * (p ^ e : ℤ) ^ 2 := by push_cast; ring
          have h2 : (a : ℤ) ^ 2 - (c.val : ℤ) = -((p ^ e : ℤ) * d) := by
            push_cast at hd; linarith [hd]
          rw [h1, h2, hm]
          have h3 : -((p ^ e : ℤ) * d) + 2 * (a : ℤ) * (tZ.val : ℤ) * (p ^ e : ℤ) =
              (p ^ e : ℤ) * (2 * (a : ℤ) * (tZ.val : ℤ) - d) := by ring
          rw [h3, hk]
          push_cast [pow_succ]; ring
        have hzero : ((((a + tZ.val * p ^ e : ℕ) : ℤ) ^ 2 - (c.val : ℤ) : ℤ) : ZMod (p ^ (e + 1))) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (e + 1))).mpr hfull
        have hcast_eq : (((a + tZ.val * p ^ e : ℕ) : ZMod (p ^ (e + 1))) ^ 2) = (c.val : ZMod (p ^ (e + 1))) := by
          rw [← sub_eq_zero]
          simpa using hzero
        simpa [u, sq] using hcast_eq
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_sq⟩, hu_proj⟩

/-- Sum of `sqCountMod (p^e) c` over all multiples of `p` in `ZMod (p^e)` equals `p^(e-1)`
(average is identically `1`!). -/
lemma sum_sqCountMod_multiples_of_p {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)] :
    ∑ c ∈ Finset.univ.filter (fun c : ZMod (p ^ e) => p ∣ c.val), sqCountMod (p ^ e) c =
      p ^ (e - 1) := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  -- Double count: `∑_{c : p ∣ c} #{u : u^2 = c} = #{u ∈ ZMod (p^e) : p ∣ (u*u).val} = #{u : p ∣ u.val}`!
  have hswap :
      (∑ c ∈ Finset.univ.filter (fun c : ZMod (p ^ e) => p ∣ c.val), sqCountMod (p ^ e) c) =
      (Finset.univ.filter (fun u : ZMod (p ^ e) => p ∣ u.val)).card := by
    have h1 : ∀ c : ZMod (p ^ e), sqCountMod (p ^ e) c =
        ∑ u : ZMod (p ^ e), if u * u = c then 1 else 0 := by
      intro c; unfold sqCountMod; rw [Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ u : ZMod (p ^ e),
        (∑ c ∈ Finset.univ.filter (fun c : ZMod (p ^ e) => p ∣ c.val),
          if u * u = c then 1 else 0) = if p ∣ u.val then 1 else 0 := by
      intro u
      rw [Finset.sum_ite_eq]
      by_cases hu : p ∣ u.val
      · have hu2 : p ∣ (u * u).val := by
          rw [ZMod.val_mul, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hdvd,
              ← Nat.dvd_iff_mod_eq_zero]
          exact dvd_mul_of_dvd_left hu _
        simp [hu, hu2]
      · have hu2 : ¬ p ∣ (u * u).val := by
          intro h2
          rw [ZMod.val_mul, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hdvd,
              ← Nat.dvd_iff_mod_eq_zero] at h2
          exact hu ((hp.dvd_mul.mp h2).elim id id)
        simp [hu, hu2]
    simp_rw [hinner, ← Finset.card_filter]
  rw [hswap]
  -- Bijection `range (p^(e-1)) ↔ {u ∈ ZMod (p^e) : p ∣ u.val}` via `k ↦ (p * k : ZMod (p^e))`
  have hpe_eq : p * p ^ (e - 1) = p ^ e := by
    conv_rhs => rw [← Nat.sub_add_cancel he, pow_succ, mul_comm]
  rw [← Finset.card_range (p ^ (e - 1))]
  symm
  refine Finset.card_bij (fun k _ => ((p * k : ℕ) : ZMod (p ^ e))) ?_ ?_ ?_
  · intro k hk
    have hk_lt : k < p ^ (e - 1) := Finset.mem_range.mp hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [← hpe_eq]; exact Nat.mul_lt_mul_of_pos_left hk_lt hp.pos)]
    exact dvd_mul_right p k
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : p * k₁ < p ^ e := by rw [← hpe_eq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk₁) hp.pos
    have h2 : p * k₂ < p ^ e := by rw [← hpe_eq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk₂) hp.pos
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
    exact Nat.eq_of_mul_eq_mul_left hp.pos hv
  · intro u hu
    have hp_dvd_u : p ∣ u.val := (Finset.mem_filter.mp hu).2
    rcases hp_dvd_u with ⟨k, hk⟩
    have hk_lt : k < p ^ (e - 1) := by
      have hu_lt : u.val < p ^ e := ZMod.val_lt u
      rw [hk, ← hpe_eq] at hu_lt
      exact Nat.lt_of_mul_lt_mul_left hu_lt
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    rw [← hk, ZMod.natCast_zmod_val]

/-- Count of multiples of `p` in `ZMod (p^e)` equals `p^(e-1)`. -/
lemma card_multiples_of_p {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)] :
    (Finset.univ.filter (fun c : ZMod (p ^ e) => p ∣ c.val)).card = p ^ (e - 1) := by
  have hpe_eq : p * p ^ (e - 1) = p ^ e := by
    conv_rhs => rw [← Nat.sub_add_cancel he, pow_succ, mul_comm]
  rw [← Finset.card_range (p ^ (e - 1))]
  symm
  refine Finset.card_bij (fun k _ => ((p * k : ℕ) : ZMod (p ^ e))) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [← hpe_eq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk) hp.pos)]
    exact dvd_mul_right p k
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : p * k₁ < p ^ e := by rw [← hpe_eq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk₁) hp.pos
    have h2 : p * k₂ < p ^ e := by rw [← hpe_eq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk₂) hp.pos
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
    exact Nat.eq_of_mul_eq_mul_left hp.pos hv
  · intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨k, hk⟩
    have hk_lt : k < p ^ (e - 1) := by
      have hu_lt := ZMod.val_lt u; rw [hk, ← hpe_eq] at hu_lt; exact Nat.lt_of_mul_lt_mul_left hu_lt
    exact ⟨k, Finset.mem_range.mpr hk_lt, by rw [← hk, ZMod.natCast_zmod_val]⟩

/-- Sum of `jacobiSym u.val p` over all units `u ∈ (ZMod (p^e))ˣ` vanishes identically! -/
lemma sum_units_jacobi_eq_zero {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    [NeZero (p ^ e)] :
    ∑ u : (ZMod (p ^ e))ˣ, jacobiSym ((u : ZMod (p ^ e)).val : ℤ) p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  -- Find `g ∈ ZMod p` with `legendreSym p g.val = -1`!
  have hex_nr : ∃ g : ℕ, ¬ p ∣ g ∧ jacobiSym (g : ℤ) p = -1 := by
    have hne : ∃ a : ZMod p, ¬ IsSquare a := by
      by_contra hall
      push Not at hall
      have hcard : Fintype.card (ZMod p) ≤ (Finset.univ.image (fun x : ZMod p => x * x)).card := by
        have hsub : (Finset.univ : Finset (ZMod p)) ⊆ Finset.univ.image (fun x : ZMod p => x * x) := by
          intro a _; rcases hall a with ⟨x, rfl⟩
          exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
        exact Finset.card_le_card hsub
      -- `1` and `-1` have the same square and `1 ≠ -1` since `p` is odd!
      have h1ne : (1 : ZMod p) ≠ (-1 : ZMod p) := by
        intro h
        have h2 : (2 : ZMod p) = 0 := by linear_combination h
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
        have hp3 : 3 ≤ p := by rcases hodd with ⟨m, hm⟩; have := hp.two_le; omega
        exact absurd (Nat.le_of_dvd (by norm_num) hd) (by omega)
      have hlt : (Finset.univ.image (fun x : ZMod p => x * x)).card < (Finset.univ : Finset (ZMod p)).card := by
        have hsub : Finset.univ.image (fun x : ZMod p => x * x) ⊆
            (Finset.univ.erase (-1 : ZMod p)).image (fun x : ZMod p => x * x) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
          by_cases hx : x = -1
          · subst hx
            exact Finset.mem_image.mpr ⟨1, Finset.mem_erase.mpr ⟨h1ne, Finset.mem_univ _⟩, by norm_num⟩
          · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
        calc (Finset.univ.image (fun x : ZMod p => x * x)).card
            ≤ ((Finset.univ.erase (-1 : ZMod p)).image (fun x : ZMod p => x * x)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.erase (-1 : ZMod p)).card := Finset.card_image_le
          _ < (Finset.univ : Finset (ZMod p)).card :=
              Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_univ _))
      rw [Finset.card_univ] at hlt; omega
    rcases hne with ⟨a, ha⟩
    have ha_ne0 : a ≠ 0 := by intro h0; subst h0; exact ha ⟨0, by simp⟩
    have ha_ndvd : ¬ p ∣ a.val := by
      intro hd; apply ha_ne0; rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_zero_iff]; exact hd
    refine ⟨a.val, ha_ndvd, ?_⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
    simpa using ha
  rcases hex_nr with ⟨g, hg_ndvd, hg_jac⟩
  have hcop : Nat.Coprime g (p ^ e) := (hp.coprime_iff_not_dvd.mpr hg_ndvd).symm.pow_right e
  let gu : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime g hcop
  have hmul :
      (∑ u : (ZMod (p ^ e))ˣ, jacobiSym ((u : ZMod (p ^ e)).val : ℤ) p) =
      -(∑ u : (ZMod (p ^ e))ˣ, jacobiSym ((u : ZMod (p ^ e)).val : ℤ) p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun u _ => gu * u) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ h; exact mul_left_cancel h
    · intro u _; exact ⟨gu⁻¹ * u, Finset.mem_univ _, by simp⟩
    · intro u _
      have hval_mod : ((gu * u : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)).val % p =
          (g * (u : ZMod (p ^ e)).val) % p := by
        rw [Units.val_mul, ZMod.val_mul, Nat.mod_mod_of_dvd _ hdvd]
        have hgu_val : (gu : ZMod (p ^ e)).val % p = g % p := by
          change ((g : ZMod (p ^ e)).val) % p = g % p
          rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd]
        rw [Nat.mul_mod, hgu_val, ← Nat.mul_mod]
      have hj : jacobiSym ((((gu * u : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)).val : ℤ)) p =
          jacobiSym ((g : ℤ) * ((u : ZMod (p ^ e)).val : ℤ)) p := by
        apply jacobiSym.mod_left'
        exact_mod_cast hval_mod
      rw [hj, jacobiSym.mul_left, hg_jac]; ring
  omega

/-- Unit scaling preserves `isPrimModP` and commutes with `gMulModP`. -/
lemma isPrimModP_unit_mul {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)]
    (t : (ZMod (p ^ e))ˣ) (w : ZMod (p ^ e) × ZMod (p ^ e)) :
    isPrimModP p e ((t : ZMod (p ^ e)) * w.1, (t : ZMod (p ^ e)) * w.2) ↔ isPrimModP p e w := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  have ht_ndvd : ¬ p ∣ (t : ZMod (p ^ e)).val := by
    intro hpt
    have h1 := congrArg ZMod.val t.mul_inv
    rw [ZMod.val_one, ZMod.val_mul] at h1
    have h0 : 1 % p = 0 := by
      rw [← h1, Nat.mod_mod_of_dvd _ hdvd, ← Nat.dvd_iff_mod_eq_zero]
      exact dvd_mul_of_dvd_left hpt _
    have h1lt : 1 < p := hp.one_lt
    rw [Nat.mod_eq_of_lt h1lt] at h0; omega
  have hcoord : ∀ x : ZMod (p ^ e), p ∣ ((t : ZMod (p ^ e)) * x).val ↔ p ∣ x.val := by
    intro x
    rw [ZMod.val_mul, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hdvd, ← Nat.dvd_iff_mod_eq_zero,
        hp.dvd_mul]
    exact ⟨fun h => h.resolve_left ht_ndvd, fun h => Or.inr h⟩
  unfold isPrimModP
  simp only [hcoord]

lemma gMulModP_unit_mul {p e : ℕ} (t : ZMod (p ^ e)) (w : ZMod (p ^ e) × ZMod (p ^ e))
    (z : GaussianInt) :
    gMulModP p e (t * w.1, t * w.2) z = (t * (gMulModP p e w z).1, t * (gMulModP p e w z).2) := by
  unfold gMulModP
  ext <;> ring

/-- **Core Unit-and-Fiber Cancellation Lemma**:
for any odd prime `p`, `e ≥ 1`, any `z` primitive mod `p`, and any subset `W ⊆ (ZMod (p^e))²`
that is closed under unit scaling AND whose membership depends only on `w mod p`,
`∑ w ∈ W, (sqCountMod (p^e) (gMulModP p e w z).2 : ℤ) = W.card`! -/
lemma sum_sqCountMod_eq_card_of_mod_p_invariant {p e : ℕ} (hp : p.Prime) (hodd : Odd p)
    (he : 1 ≤ e) [NeZero (p ^ e)] {z : GaussianInt} (hz : ¬ ((p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im))
    (W : Finset (ZMod (p ^ e) × ZMod (p ^ e)))
    (hunit : ∀ (t : (ZMod (p ^ e))ˣ) (w : ZMod (p ^ e) × ZMod (p ^ e)),
      w ∈ W → ((t : ZMod (p ^ e)) * w.1, (t : ZMod (p ^ e)) * w.2) ∈ W)
    (hmodp : ∀ (w w' : ZMod (p ^ e) × ZMod (p ^ e)),
      w.1.val % p = w'.1.val % p → w.2.val % p = w'.2.val % p → (w ∈ W ↔ w' ∈ W)) :
    (∑ w ∈ W, (sqCountMod (p ^ e) (gMulModP p e w z).2 : ℤ)) = (W.card : ℤ) := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  set Wunit := W.filter (fun w => ¬ p ∣ (gMulModP p e w z).2.val)
  set Wmult := W.filter (fun w => p ∣ (gMulModP p e w z).2.val)
  have hsplit :
      (∑ w ∈ W, (sqCountMod (p ^ e) (gMulModP p e w z).2 : ℤ)) =
      (∑ w ∈ Wunit, (sqCountMod (p ^ e) (gMulModP p e w z).2 : ℤ)) +
      (∑ w ∈ Wmult, (sqCountMod (p ^ e) (gMulModP p e w z).2 : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not W (fun w => ¬ p ∣ (gMulModP p e w z).2.val)]
    congr 1
    apply Finset.sum_congr (by ext w; simp [Wmult]) (fun _ _ => rfl)
  have : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  have hcard_split : (W.card : ℤ) = (Wunit.card : ℤ) + (Wmult.card : ℤ) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := W)
      (p := fun w => ¬ p ∣ (gMulModP p e w z).2.val)
    have h2 : W.filter (fun w => ¬ ¬ p ∣ (gMulModP p e w z).2.val) = Wmult := by
      ext w; simp [Wmult]
    rw [h2] at h1; exact_mod_cast h1.symm
  -- Part 1: On `Wunit`, sum over units `t ∈ (ZMod (p^e))ˣ` kills `jacobiSym`!
  have hPart1 : (∑ w ∈ Wunit, (sqCountMod (p ^ e) (gMulModP p e w z).2 : ℤ)) = (Wunit.card : ℤ) := by
    have heval : ∀ w ∈ Wunit,
        (sqCountMod (p ^ e) (gMulModP p e w z).2 : ℤ) =
          1 + jacobiSym ((gMulModP p e w z).2.val : ℤ) p := fun w hw =>
      sqCountMod_unit_eq_one_add_jacobi hp hodd he (Finset.mem_filter.mp hw).2
    rw [Finset.sum_congr rfl heval, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hjac_zero : ∑ w ∈ Wunit, jacobiSym ((gMulModP p e w z).2.val : ℤ) p = 0 := by
      -- Multiply by `|(ZMod (p^e))ˣ| > 0` and average over `t ∈ (ZMod (p^e))ˣ`!
      have hcard_u : 0 < Fintype.card (ZMod (p ^ e))ˣ := Fintype.card_pos
      have havg : (Fintype.card (ZMod (p ^ e))ˣ : ℤ) *
          (∑ w ∈ Wunit, jacobiSym ((gMulModP p e w z).2.val : ℤ) p) = 0 := by
        have hstep : ∀ t : (ZMod (p ^ e))ˣ,
            (∑ w ∈ Wunit, jacobiSym ((gMulModP p e w z).2.val : ℤ) p) =
            ∑ w ∈ Wunit, jacobiSym ((((t : ZMod (p ^ e)) * (gMulModP p e w z).2).val : ℤ)) p := by
          intro t
          symm
          refine Finset.sum_bij (fun w _ => ((t : ZMod (p ^ e)) * w.1, (t : ZMod (p ^ e)) * w.2))
            ?_ ?_ ?_ ?_
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwW, hwnd⟩
            rw [Finset.mem_filter]
            refine ⟨hunit t w hwW, ?_⟩
            rw [gMulModP_unit_mul]
            intro hpd
            rw [ZMod.val_mul, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hdvd,
                ← Nat.dvd_iff_mod_eq_zero, hp.dvd_mul] at hpd
            rcases hpd with ht0 | hw0
            · have h1 := congrArg ZMod.val t.mul_inv
              rw [ZMod.val_one, ZMod.val_mul] at h1
              have h0 : 1 % p = 0 := by
                rw [← h1, Nat.mod_mod_of_dvd _ hdvd, ← Nat.dvd_iff_mod_eq_zero]
                exact dvd_mul_of_dvd_left ht0 _
              rw [Nat.mod_eq_of_lt hp.one_lt] at h0; omega
            · exact hwnd hw0
          · intro w₁ _ w₂ _ h
            have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
            exact Prod.ext (t.isUnit.mul_left_cancel h1) (t.isUnit.mul_left_cancel h2)
          · intro w hw
            rcases Finset.mem_filter.mp hw with ⟨hwW, hwnd⟩
            set w' := (((t⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * w.1,
                       ((t⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * w.2)
            have hw'_mem : w' ∈ Wunit := by
              rw [Finset.mem_filter]
              refine ⟨hunit t⁻¹ w hwW, ?_⟩
              rw [gMulModP_unit_mul]
              intro hpd
              rw [ZMod.val_mul, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hdvd,
                  ← Nat.dvd_iff_mod_eq_zero, hp.dvd_mul] at hpd
              rcases hpd with ht0 | hw0
              · have h1 := congrArg ZMod.val (t⁻¹).mul_inv
                rw [ZMod.val_one, ZMod.val_mul] at h1
                have h0 : 1 % p = 0 := by
                  rw [← h1, Nat.mod_mod_of_dvd _ hdvd, ← Nat.dvd_iff_mod_eq_zero]
                  exact dvd_mul_of_dvd_left ht0 _
                rw [Nat.mod_eq_of_lt hp.one_lt] at h0; omega
              · exact hwnd hw0
            refine ⟨w', hw'_mem, ?_⟩
            dsimp only [w']; ext <;> simp [← mul_assoc]
          · intro w _; rw [gMulModP_unit_mul]
        calc (Fintype.card (ZMod (p ^ e))ˣ : ℤ) *
              (∑ w ∈ Wunit, jacobiSym ((gMulModP p e w z).2.val : ℤ) p)
            = ∑ t : (ZMod (p ^ e))ˣ, ∑ w ∈ Wunit, jacobiSym ((gMulModP p e w z).2.val : ℤ) p := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ∑ t : (ZMod (p ^ e))ˣ, ∑ w ∈ Wunit,
                jacobiSym ((((t : ZMod (p ^ e)) * (gMulModP p e w z).2).val : ℤ)) p :=
              Finset.sum_congr rfl (fun t _ => hstep t)
          _ = ∑ w ∈ Wunit, ∑ t : (ZMod (p ^ e))ˣ,
                jacobiSym ((((t : ZMod (p ^ e)) * (gMulModP p e w z).2).val : ℤ)) p :=
              Finset.sum_comm
          _ = ∑ w ∈ Wunit, (0 : ℤ) := by
              refine Finset.sum_congr rfl fun w hw => ?_
              have hfactor : ∀ t : (ZMod (p ^ e))ˣ,
                  jacobiSym ((((t : ZMod (p ^ e)) * (gMulModP p e w z).2).val : ℤ)) p =
                  jacobiSym ((t : ZMod (p ^ e)).val : ℤ) p *
                    jacobiSym ((gMulModP p e w z).2.val : ℤ) p := by
                intro t
                rw [← jacobiSym.mul_left]
                apply jacobiSym.mod_left'
                rw [ZMod.val_mul]
                exact_mod_cast Nat.mod_mod_of_dvd _ hdvd
              simp_rw [hfactor, ← Finset.sum_mul, sum_units_jacobi_eq_zero hp hodd he, zero_mul]
          _ = 0 := Finset.sum_const_zero
      exact (mul_eq_zero.mp havg).resolve_left (by exact_mod_cast hcard_u.ne')
    omega
  -- Part 2: On `Wmult`, shifting `w ↦ w + p * v` sweeps `(gMulModP w z).2` uniformly over all multiples of `p`!
  have hPart2 : (∑ w ∈ Wmult, (sqCountMod (p ^ e) (gMulModP p e w z).2 : ℤ)) = (Wmult.card : ℤ) := by
    -- Pick a coordinate of `z` not divisible by `p`, so shifting the complementary coordinate of `w`
    -- by `p * k` (`k ∈ range (p^(e-1))`) shifts `(gMulModP w z).2` bijectively across all multiples of `p`!
    have hpe_eq : p * p ^ (e - 1) = p ^ e := by
      conv_rhs => rw [← Nat.sub_add_cancel he, pow_succ, mul_comm]
    have hp_pos : 0 < p := hp.pos
    have hpe_pos : 0 < p ^ (e - 1) := pow_pos hp_pos _
    have hpe_posZ : (0 : ℤ) < (p ^ e : ℤ) := by exact_mod_cast pow_pos hp_pos e
    -- Let `δ : ZMod (p^e) × ZMod (p^e)` satisfy `p ∣ δ.1.val`, `p ∣ δ.2.val`, and `(gMulModP δ z).2 = p * u` with `p ∤ u`!
    have hex_shift : ∃ δ : ZMod (p ^ e) × ZMod (p ^ e),
        (∀ w : ZMod (p ^ e) × ZMod (p ^ e),
          (w.1 + δ.1).val % p = w.1.val % p ∧ (w.2 + δ.2).val % p = w.2.val % p) ∧
        (∀ k : ℕ, ∃ u : ℕ, Nat.Coprime u (p ^ (e - 1)) ∧
          (gMulModP p e (k • δ) z).2 = ((p * (k * u) : ℕ) : ZMod (p ^ e))) := by
      by_cases hre : ¬ (p : ℤ) ∣ z.re
      · -- Shift `w.2` by `(p : ZMod (p^e))`! Then `(gMulModP (0, p) z).2 = p * z.re`!
        set a : ℕ := (z.re % (p ^ e : ℤ)).toNat
        have ha_eq : (a : ZMod (p ^ e)) = (z.re : ZMod (p ^ e)) := by
          dsimp only [a]
          have hnn : 0 ≤ z.re % (p ^ e : ℤ) := Int.emod_nonneg _ hpe_posZ.ne'
          have hcast : (((z.re % (p ^ e : ℤ)).toNat : ℤ) : ZMod (p ^ e)) = (z.re % (p ^ e : ℤ) : ZMod (p ^ e)) := by
            rw [Int.toNat_of_nonneg hnn]
          rw [← Int.cast_natCast, hcast]
          rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact ⟨-(z.re / (p ^ e : ℤ)), by push_cast; linarith [Int.emod_add_mul_ediv z.re (p ^ e : ℤ)]⟩
        have ha_cop : Nat.Coprime a (p ^ (e - 1)) := by
          refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right (e - 1)
          intro hpa
          apply hre
          have hnn : 0 ≤ z.re % (p ^ e : ℤ) := Int.emod_nonneg _ hpe_posZ.ne'
          have h1 : (p : ℤ) ∣ z.re % (p ^ e : ℤ) := by
            rw [← Int.toNat_of_nonneg hnn]; exact_mod_cast hpa
          have h2 : (p : ℤ) ∣ (p ^ e : ℤ) := by exact_mod_cast hdvd
          have hdiv := Int.emod_add_mul_ediv z.re (p ^ e : ℤ)
          rw [← hdiv]; exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
        refine ⟨(0, (p : ZMod (p ^ e))), ?_, fun k => ⟨a, ha_cop, ?_⟩⟩
        · intro w
          refine ⟨by simp, ?_⟩
          rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hdvd, ZMod.val_natCast,
              Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_self]
          simp
        · unfold gMulModP
          simp only [Prod.smul_fst, Prod.smul_snd]
          simp only [smul_zero, zero_mul, zero_add, nsmul_eq_mul, ← ha_eq]
          push_cast; ring
      · -- Then `¬ (p : ℤ) ∣ z.im`; shift `w.1` by `(p : ZMod (p^e))`!
        have him : ¬ (p : ℤ) ∣ z.im := fun h => hz ⟨not_not.mp hre, h⟩
        set a : ℕ := (z.im % (p ^ e : ℤ)).toNat
        have ha_eq : (a : ZMod (p ^ e)) = (z.im : ZMod (p ^ e)) := by
          dsimp only [a]
          have hnn : 0 ≤ z.im % (p ^ e : ℤ) := Int.emod_nonneg _ hpe_posZ.ne'
          have hcast : (((z.im % (p ^ e : ℤ)).toNat : ℤ) : ZMod (p ^ e)) = (z.im % (p ^ e : ℤ) : ZMod (p ^ e)) := by
            rw [Int.toNat_of_nonneg hnn]
          rw [← Int.cast_natCast, hcast]
          rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact ⟨-(z.im / (p ^ e : ℤ)), by push_cast; linarith [Int.emod_add_mul_ediv z.im (p ^ e : ℤ)]⟩
        have ha_cop : Nat.Coprime a (p ^ (e - 1)) := by
          refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right (e - 1)
          intro hpa
          apply him
          have hnn : 0 ≤ z.im % (p ^ e : ℤ) := Int.emod_nonneg _ hpe_posZ.ne'
          have h1 : (p : ℤ) ∣ z.im % (p ^ e : ℤ) := by
            rw [← Int.toNat_of_nonneg hnn]; exact_mod_cast hpa
          have h2 : (p : ℤ) ∣ (p ^ e : ℤ) := by exact_mod_cast hdvd
          have hdiv := Int.emod_add_mul_ediv z.im (p ^ e : ℤ)
          rw [← hdiv]; exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)
        refine ⟨((p : ZMod (p ^ e)), 0), ?_, fun k => ⟨a, ha_cop, ?_⟩⟩
        · intro w
          refine ⟨?_, by simp⟩
          rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hdvd, ZMod.val_natCast,
              Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd, Nat.mod_self]
          simp
        · unfold gMulModP
          simp only [Prod.smul_fst, Prod.smul_snd]
          simp only [smul_zero, zero_mul, nsmul_eq_mul, ← ha_eq]
          push_cast; ring
    rcases hex_shift with ⟨δ, hδ_mod, hδ_im⟩
    -- Notice `w ↦ w + k • δ` is a bijection `Wmult → Wmult` for every `k ∈ range (p^(e-1))`!
    have hδ_k_mod : ∀ (k : ℕ) (w : ZMod (p ^ e) × ZMod (p ^ e)),
        (w.1 + (k • δ).1).val % p = w.1.val % p ∧ (w.2 + (k • δ).2).val % p = w.2.val % p := by
      intro k
      induction k with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        have h1 : w.1 + ((k + 1) • δ).1 = (w.1 + (k • δ).1) + δ.1 := by
          simp [add_smul, add_assoc]
        have h2 : w.2 + ((k + 1) • δ).2 = (w.2 + (k • δ).2) + δ.2 := by
          simp [add_smul, add_assoc]
        rw [h1, h2]
        exact ⟨(hδ_mod (w + k • δ)).1.trans (ih w).1, (hδ_mod (w + k • δ)).2.trans (ih w).2⟩
    have hshift_bij : ∀ k : ℕ,
        (∑ w ∈ Wmult, (sqCountMod (p ^ e) (gMulModP p e w z).2 : ℤ)) =
        ∑ w ∈ Wmult, (sqCountMod (p ^ e) (gMulModP p e (w + k • δ) z).2 : ℤ) := by
      intro k
      symm
      refine Finset.sum_bij (fun w _ => w + k • δ) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwW, hw_dvd⟩
        rw [Finset.mem_filter]
        refine ⟨(hmodp w (w + k • δ) (hδ_k_mod k w).1.symm (hδ_k_mod k w).2.symm).mp hwW, ?_⟩
        obtain ⟨u, _, hu_eq⟩ := hδ_im k
        have hadd : (gMulModP p e (w + k • δ) z).2 =
            (gMulModP p e w z).2 + (gMulModP p e (k • δ) z).2 := by
          unfold gMulModP; simp; ring
        rw [hadd, hu_eq, ZMod.val_add, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hdvd,
            Nat.add_mod, Nat.mod_eq_zero_of_dvd hw_dvd, zero_add, ZMod.val_natCast,
            Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod_right, Nat.zero_mod]
      · intro w₁ _ w₂ _ h; exact add_right_cancel h
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwW, hw_dvd⟩
        set k' : ℕ := (p ^ e - k % (p ^ e)) % (p ^ e)
        have hkk' : ((k' + k : ℕ) : ZMod (p ^ e)) = 0 := by
          have : p ^ e ∣ (k' + k) := by
            have hlt : k % (p ^ e) < p ^ e := Nat.mod_lt k (pow_pos hp_pos e)
            have hdiv := Nat.div_add_mod k (p ^ e)
            by_cases h0 : k % (p ^ e) = 0
            · have hk'0 : k' = 0 := by dsimp only [k']; rw [h0, Nat.sub_zero, Nat.mod_self]
              refine ⟨k / (p ^ e), ?_⟩
              omega
            · have hk'val : k' = p ^ e - k % (p ^ e) := by
                dsimp only [k']
                exact Nat.mod_eq_of_lt (Nat.sub_lt (pow_pos hp_pos e) (Nat.pos_of_ne_zero h0))
              refine ⟨k / (p ^ e) + 1, ?_⟩
              have hmul : p ^ e * (k / (p ^ e) + 1) = p ^ e * (k / (p ^ e)) + p ^ e := by ring
              rw [hk'val, hmul]
              have hle : k % (p ^ e) ≤ p ^ e := hlt.le
              have hsub : p ^ e - k % (p ^ e) + k % (p ^ e) = p ^ e := Nat.sub_add_cancel hle
              calc p ^ e - k % (p ^ e) + k
                  = p ^ e - k % (p ^ e) + (p ^ e * (k / (p ^ e)) + k % (p ^ e)) := by rw [hdiv]
                _ = p ^ e * (k / (p ^ e)) + (p ^ e - k % (p ^ e) + k % (p ^ e)) := by ring
                _ = p ^ e * (k / (p ^ e)) + p ^ e := by rw [hsub]
          exact (ZMod.natCast_eq_zero_iff _ _).mpr this
        have hkk'_push : (k' : ZMod (p ^ e)) + (k : ZMod (p ^ e)) = 0 := by
          simpa [Nat.cast_add] using hkk'
        have hcancel : (w + k' • δ) + k • δ = w := by
          rw [add_assoc, ← add_smul]
          ext
          · simp [nsmul_eq_mul, hkk'_push]
          · simp [nsmul_eq_mul, hkk'_push]
        refine ⟨w + k' • δ, Finset.mem_filter.mpr ⟨
          (hmodp w (w + k' • δ) (hδ_k_mod k' w).1.symm (hδ_k_mod k' w).2.symm).mp hwW, ?_⟩, hcancel⟩
        obtain ⟨u, _, hu_eq⟩ := hδ_im k'
        have hadd : (gMulModP p e (w + k' • δ) z).2 =
            (gMulModP p e w z).2 + (gMulModP p e (k' • δ) z).2 := by
          unfold gMulModP; simp; ring
        rw [hadd, hu_eq, ZMod.val_add, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hdvd,
            Nat.add_mod, Nat.mod_eq_zero_of_dvd hw_dvd, zero_add, ZMod.val_natCast,
            Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod_right, Nat.zero_mod]
    -- Average over `k ∈ Finset.range (p^(e-1))`: for EVERY `w ∈ Wmult`, `k ↦ (gMulModP (w + k•δ) z).2`
    -- is a bijection `range (p^(e-1)) → {c ∈ ZMod (p^e) : p ∣ c.val}`!
    have havg : ((p ^ (e - 1) : ℕ) : ℤ) *
        (∑ w ∈ Wmult, (sqCountMod (p ^ e) (gMulModP p e w z).2 : ℤ)) =
        ((p ^ (e - 1) : ℕ) : ℤ) * (Wmult.card : ℤ) := by
      calc ((p ^ (e - 1) : ℕ) : ℤ) *
            (∑ w ∈ Wmult, (sqCountMod (p ^ e) (gMulModP p e w z).2 : ℤ))
          = ∑ k ∈ Finset.range (p ^ (e - 1)),
              ∑ w ∈ Wmult, (sqCountMod (p ^ e) (gMulModP p e w z).2 : ℤ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ∑ k ∈ Finset.range (p ^ (e - 1)),
              ∑ w ∈ Wmult, (sqCountMod (p ^ e) (gMulModP p e (w + k • δ) z).2 : ℤ) :=
            Finset.sum_congr rfl (fun k _ => hshift_bij k)
        _ = ∑ w ∈ Wmult, ∑ k ∈ Finset.range (p ^ (e - 1)),
              (sqCountMod (p ^ e) (gMulModP p e (w + k • δ) z).2 : ℤ) := Finset.sum_comm
        _ = ∑ w ∈ Wmult, ((p ^ (e - 1) : ℕ) : ℤ) := by
            refine Finset.sum_congr rfl fun w hw => ?_
            have hw_dvd : p ∣ (gMulModP p e w z).2.val := (Finset.mem_filter.mp hw).2
            obtain ⟨u, hu_cop, hu1⟩ := hδ_im 1
            have hu_all : ∀ k : ℕ, (gMulModP p e (k • δ) z).2 = ((p * (k * u) : ℕ) : ZMod (p ^ e)) := by
              intro k
              have hk : (gMulModP p e (k • δ) z).2 = (k : ZMod (p ^ e)) * (gMulModP p e ((1 : ℕ) • δ) z).2 := by
                unfold gMulModP; simp; ring
              rw [hk, hu1]
              push_cast; ring
            have hsum_nat :
                (∑ k ∈ Finset.range (p ^ (e - 1)), sqCountMod (p ^ e) (gMulModP p e (w + k • δ) z).2) =
                ∑ c ∈ Finset.univ.filter (fun c : ZMod (p ^ e) => p ∣ c.val), sqCountMod (p ^ e) c := by
              refine Finset.sum_bij (fun k _ => (gMulModP p e (w + k • δ) z).2) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro k _
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                have hadd : (gMulModP p e (w + k • δ) z).2 =
                    (gMulModP p e w z).2 + (gMulModP p e (k • δ) z).2 := by
                  unfold gMulModP; simp; ring
                rw [hadd, hu_all k, ZMod.val_add, Nat.dvd_iff_mod_eq_zero,
                    Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mod_eq_zero_of_dvd hw_dvd,
                    zero_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd,
                    Nat.mul_mod_right, Nat.zero_mod]
              · intro k₁ hk₁ k₂ hk₂ heq
                have hadd1 : (gMulModP p e (w + k₁ • δ) z).2 =
                    (gMulModP p e w z).2 + ((p * (k₁ * u) : ℕ) : ZMod (p ^ e)) := by
                  rw [← hu_all k₁]; unfold gMulModP; simp; ring
                have hadd2 : (gMulModP p e (w + k₂ • δ) z).2 =
                    (gMulModP p e w z).2 + ((p * (k₂ * u) : ℕ) : ZMod (p ^ e)) := by
                  rw [← hu_all k₂]; unfold gMulModP; simp; ring
                rw [hadd1, hadd2] at heq
                have hcanc := add_left_cancel heq
                have hdiff : ((p ^ e : ℕ) : ℤ) ∣ (((p * (k₁ * u) : ℕ) : ℤ) - ((p * (k₂ * u) : ℕ) : ℤ)) := by
                  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                  push_cast; exact sub_eq_zero.mpr (by simpa using hcanc)
                have hdiff2 : ((p ^ (e - 1) : ℕ) : ℤ) ∣ (((k₁ : ℤ) - (k₂ : ℤ)) * (u : ℤ)) := by
                  rcases hdiff with ⟨m, hm⟩
                  refine ⟨m, ?_⟩
                  have hp_posZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
                  have hpeZ : (p : ℤ) * ((p ^ (e - 1) : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) := by
                    exact_mod_cast hpe_eq
                  have hrew : (p : ℤ) * (((k₁ : ℤ) - (k₂ : ℤ)) * (u : ℤ)) =
                      (p : ℤ) * (((p ^ (e - 1) : ℕ) : ℤ) * m) := by
                    calc (p : ℤ) * (((k₁ : ℤ) - (k₂ : ℤ)) * (u : ℤ))
                        = ((p * (k₁ * u) : ℕ) : ℤ) - ((p * (k₂ * u) : ℕ) : ℤ) := by push_cast; ring
                      _ = ((p ^ e : ℕ) : ℤ) * m := hm
                      _ = (p : ℤ) * (((p ^ (e - 1) : ℕ) : ℤ) * m) := by rw [← hpeZ]; ring
                  exact mul_left_cancel₀ hp_posZ.ne' hrew
                have hcopZ : IsCoprime (u : ℤ) ((p ^ (e - 1) : ℕ) : ℤ) :=
                  Nat.isCoprime_iff_coprime.mpr hu_cop
                have hkdvd : ((p ^ (e - 1) : ℕ) : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) :=
                  hcopZ.symm.dvd_of_dvd_mul_right hdiff2
                have hk1_lt : (k₁ : ℤ) < ((p ^ (e - 1) : ℕ) : ℤ) := by
                  exact_mod_cast Finset.mem_range.mp hk₁
                have hk2_lt : (k₂ : ℤ) < ((p ^ (e - 1) : ℕ) : ℤ) := by
                  exact_mod_cast Finset.mem_range.mp hk₂
                rcases hkdvd with ⟨m, hm⟩
                have hm0 : m = 0 := by nlinarith
                rw [hm0, mul_zero] at hm
                have hkZ : (k₁ : ℤ) = (k₂ : ℤ) := by linarith
                exact_mod_cast hkZ
              · intro c hc
                rcases (Finset.mem_filter.mp hc).2 with ⟨b, hb⟩
                rcases hw_dvd with ⟨a₀, ha₀⟩
                have : NeZero (p ^ (e - 1)) := ⟨hpe_pos.ne'⟩
                let u_unit : (ZMod (p ^ (e - 1)))ˣ := ZMod.unitOfCoprime u hu_cop
                set kZ : ZMod (p ^ (e - 1)) := ((b : ZMod (p ^ (e - 1))) - (a₀ : ZMod (p ^ (e - 1)))) *
                  ((u_unit⁻¹ : (ZMod (p ^ (e - 1)))ˣ) : ZMod (p ^ (e - 1)))
                refine ⟨kZ.val, Finset.mem_range.mpr (ZMod.val_lt kZ), ?_⟩
                have hadd : (gMulModP p e (w + kZ.val • δ) z).2 =
                    (gMulModP p e w z).2 + ((p * (kZ.val * u) : ℕ) : ZMod (p ^ e)) := by
                  rw [← hu_all kZ.val]; unfold gMulModP; simp; ring
                rw [hadd]
                have hcongr : (((a₀ : ℤ) + (kZ.val : ℤ) * (u : ℤ) - (b : ℤ) : ℤ) : ZMod (p ^ (e - 1))) = 0 := by
                  have hkz : ((kZ.val : ℤ) : ZMod (p ^ (e - 1))) = kZ := by simp
                  have hu_eq : ((u : ℤ) : ZMod (p ^ (e - 1))) = (u_unit : ZMod (p ^ (e - 1))) := by
                    simp [u_unit]
                  push_cast [hkz, hu_eq]
                  dsimp only [kZ]
                  rw [mul_assoc, Units.inv_mul, mul_one]; ring
                have hdvd_pe1 : ((p ^ (e - 1) : ℕ) : ℤ) ∣ ((a₀ : ℤ) + (kZ.val : ℤ) * (u : ℤ) - (b : ℤ)) :=
                  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hcongr)
                have hdvd_pe : ((p ^ e : ℕ) : ℤ) ∣
                    (((gMulModP p e w z).2.val : ℤ) + ((p * (kZ.val * u) : ℕ) : ℤ) - (c.val : ℤ)) := by
                  rcases hdvd_pe1 with ⟨m, hm⟩
                  refine ⟨m, ?_⟩
                  have hpeZ : ((p ^ e : ℕ) : ℤ) = (p : ℤ) * ((p ^ (e - 1) : ℕ) : ℤ) := by
                    exact_mod_cast hpe_eq.symm
                  calc ((gMulModP p e w z).2.val : ℤ) + ((p * (kZ.val * u) : ℕ) : ℤ) - (c.val : ℤ)
                      = (p : ℤ) * ((a₀ : ℤ) + (kZ.val : ℤ) * (u : ℤ) - (b : ℤ)) := by
                        rw [ha₀, hb]; push_cast; ring
                    _ = (p : ℤ) * (((p ^ (e - 1) : ℕ) : ℤ) * m) := by rw [hm]
                    _ = ((p ^ e : ℕ) : ℤ) * m := by rw [hpeZ]; ring
                have h0 : ((((gMulModP p e w z).2.val : ℤ) + ((p * (kZ.val * u) : ℕ) : ℤ) - (c.val : ℤ) : ℤ) :
                    ZMod (p ^ e)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_pe
                rw [← sub_eq_zero]
                simpa using h0
            have := sum_sqCountMod_multiples_of_p hp he
            exact_mod_cast hsum_nat.trans this
        _ = (Wmult.card : ℤ) * ((p ^ (e - 1) : ℕ) : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((p ^ (e - 1) : ℕ) : ℤ) * (Wmult.card : ℤ) := mul_comm _ _
    exact mul_left_cancel₀ (by exact_mod_cast hpe_pos.ne') havg
  rw [hsplit, hcard_split, hPart1, hPart2]

/-- **Exact `S₁a = S₀` Identity**: for every odd prime `p`, every `e ≥ 1`, and any `z₁, z₂`
with `z₁` primitive mod `p`, `localS1a p e z₁ z₂ = localS0 p e z₁ z₂` identically! -/
theorem localS1a_eq_localS0 {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    [NeZero (p ^ e)] {z₁ z₂ : GaussianInt}
    (hz₁ : ¬ ((p : ℤ) ∣ z₁.re ∧ (p : ℤ) ∣ z₁.im)) :
    localS1a p e z₁ z₂ = localS0 p e z₁ z₂ := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  unfold localS1a localS0
  refine sum_sqCountMod_eq_card_of_mod_p_invariant hp hodd he hz₁ (validWModP' p e z₁ z₂) ?_ ?_
  · intro t w hw
    rcases Finset.mem_filter.mp hw with ⟨_, h1, h2, h3⟩
    rw [validWModP', Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (isPrimModP_unit_mul hp he t w).mpr h1, ?_, ?_⟩
    · rw [gMulModP_unit_mul]; exact (isPrimModP_unit_mul hp he t _).mpr h2
    · rw [gMulModP_unit_mul]; exact (isPrimModP_unit_mul hp he t _).mpr h3
  · intro w w' h1 h2
    have hprim_eq : ∀ u v : ZMod (p ^ e) × ZMod (p ^ e),
        u.1.val % p = v.1.val % p → u.2.val % p = v.2.val % p →
        (isPrimModP p e u ↔ isPrimModP p e v) := by
      intro u v hu1 hu2
      unfold isPrimModP
      simp only [Nat.dvd_iff_mod_eq_zero, hu1, hu2]
    have hmul_mod : ∀ z : GaussianInt,
        (gMulModP p e w z).1.val % p = (gMulModP p e w' z).1.val % p ∧
        (gMulModP p e w z).2.val % p = (gMulModP p e w' z).2.val % p := by
      intro z
      have hcast_eq : ∀ a b : ZMod (p ^ e), a.val % p = b.val % p →
          ZMod.castHom hdvd (ZMod p) a = ZMod.castHom hdvd (ZMod p) b := by
        intro a b hab
        rw [ZMod.castHom_apply, ZMod.castHom_apply, ← ZMod.natCast_zmod_val a,
            ← ZMod.natCast_zmod_val b, ZMod.cast_natCast hdvd, ZMod.cast_natCast hdvd]
        exact (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hab
      have hval_of_cast : ∀ a b : ZMod (p ^ e),
          ZMod.castHom hdvd (ZMod p) a = ZMod.castHom hdvd (ZMod p) b → a.val % p = b.val % p := by
        intro a b hab
        rw [ZMod.castHom_apply, ZMod.castHom_apply, ← ZMod.natCast_zmod_val a,
            ← ZMod.natCast_zmod_val b, ZMod.cast_natCast hdvd, ZMod.cast_natCast hdvd] at hab
        exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hab
      have hw1c := hcast_eq w.1 w'.1 h1
      have hw2c := hcast_eq w.2 w'.2 h2
      constructor
      · apply hval_of_cast; unfold gMulModP; simp only [map_sub, map_mul, hw1c, hw2c]
      · apply hval_of_cast; unfold gMulModP; simp only [map_add, map_mul, hw1c, hw2c]
    simp only [validWModP', Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hprim_eq w w' h1 h2,
        hprim_eq _ _ (hmul_mod z₁).1 (hmul_mod z₁).2,
        hprim_eq _ _ (hmul_mod z₂).1 (hmul_mod z₂).2]

/-- **Exact `S₁b = S₀` Identity**: symmetric to `localS1a_eq_localS0`. -/
theorem localS1b_eq_localS0 {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    [NeZero (p ^ e)] {z₁ z₂ : GaussianInt}
    (hz₂ : ¬ ((p : ℤ) ∣ z₂.re ∧ (p : ℤ) ∣ z₂.im)) :
    localS1b p e z₁ z₂ = localS0 p e z₁ z₂ := by
  have hsymm : validWModP' p e z₁ z₂ = validWModP' p e z₂ z₁ := by
    ext w; simp only [validWModP', Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have h1 : localS1b p e z₁ z₂ = localS1a p e z₂ z₁ := by
    unfold localS1b localS1a; rw [hsymm]
  have h0 : localS0 p e z₁ z₂ = localS0 p e z₂ z₁ := by
    unfold localS0; rw [hsymm]
  rw [h1, h0]
  exact localS1a_eq_localS0 hp hodd he hz₂

/-- **Exact Off-Prime Identity (`p ∤ Δ`)**: if `p ∤ gCross z₁ z₂`, then
`localS2 p e z₁ z₂ = localS0 p e z₁ z₂` identically for every `e ≥ 1`! -/
theorem localS2_eq_localS0_of_not_dvd {p e : ℕ} (hp : p.Prime) (hodd : Odd p) (he : 1 ≤ e)
    [NeZero (p ^ e)] {z₁ z₂ : GaussianInt}
    (hndvd : ¬ (p : ℤ) ∣ gCross z₁ z₂) :
    localS2 p e z₁ z₂ = localS0 p e z₁ z₂ := by
  have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p ^ e) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  -- Since `p ∤ Δ`, `Δ` is a unit in `ZMod (p^e)`.
  have hΔ_cop : IsCoprime (gCross z₁ z₂) ((p ^ e : ℕ) : ℤ) := by
    have h1 : IsCoprime (gCross z₁ z₂) (p : ℤ) :=
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd).symm
    exact_mod_cast h1.pow_right (n := e)
  have hΔ_unit : IsUnit ((gCross z₁ z₂ : ZMod (p ^ e))) := by
    rcases hΔ_cop with ⟨u, v, huv⟩
    exact isUnit_iff_exists_inv.mpr ⟨(u : ZMod (p ^ e)), by
      have h0 := congrArg (Int.cast (R := ZMod (p ^ e))) huv
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
        Int.cast_one] at h0
      rw [mul_comm]; simpa using h0⟩
  rcases hΔ_unit with ⟨Δu, hΔu⟩
  have hΔ_eq : (z₁.re : ZMod (p ^ e)) * (z₂.im : ZMod (p ^ e)) -
      (z₁.im : ZMod (p ^ e)) * (z₂.re : ZMod (p ^ e)) = (Δu : ZMod (p ^ e)) := by
    rw [hΔu]; unfold gCross; push_cast; ring
  have hsum_units :
      (∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ e) => ¬ p ∣ y.val), (sqCountMod (p ^ e) y : ℤ)) =
      ((Finset.univ.filter (fun y : ZMod (p ^ e) => ¬ p ∣ y.val)).card : ℤ) := by
    have heval : ∀ y ∈ Finset.univ.filter (fun y : ZMod (p ^ e) => ¬ p ∣ y.val),
        (sqCountMod (p ^ e) y : ℤ) = 1 + jacobiSym (y.val : ℤ) p := fun y hy =>
      sqCountMod_unit_eq_one_add_jacobi hp hodd he (Finset.mem_filter.mp hy).2
    rw [Finset.sum_congr rfl heval, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hjac0 : ∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ e) => ¬ p ∣ y.val),
        jacobiSym (y.val : ℤ) p = 0 := by
      have hbij : (∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ e) => ¬ p ∣ y.val),
          jacobiSym (y.val : ℤ) p) =
          ∑ u : (ZMod (p ^ e))ˣ, jacobiSym ((u : ZMod (p ^ e)).val : ℤ) p := by
        symm
        refine Finset.sum_bij (fun u _ => (u : ZMod (p ^ e))) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro u _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          intro hpu
          have h1 := congrArg ZMod.val u.mul_inv
          rw [ZMod.val_one, ZMod.val_mul] at h1
          have h0 : 1 % p = 0 := by
            rw [← h1, Nat.mod_mod_of_dvd _ hdvd, ← Nat.dvd_iff_mod_eq_zero]
            exact dvd_mul_of_dvd_left hpu _
          rw [Nat.mod_eq_of_lt hp.one_lt] at h0; omega
        · intro u₁ _ u₂ _ h; exact Units.ext h
        · intro y hy
          have hy_ndvd : ¬ p ∣ y.val := (Finset.mem_filter.mp hy).2
          have hcop : Nat.Coprime y.val (p ^ e) := (hp.coprime_iff_not_dvd.mpr hy_ndvd).symm.pow_right e
          refine ⟨ZMod.unitOfCoprime y.val hcop, Finset.mem_univ _, ?_⟩
          change (y.val : ZMod (p ^ e)) = y
          exact ZMod.natCast_zmod_val y
      rw [hbij, sum_units_jacobi_eq_zero hp hodd he]
    omega
  have hsum_mults :
      (∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ e) => p ∣ y.val), (sqCountMod (p ^ e) y : ℤ)) =
      ((Finset.univ.filter (fun y : ZMod (p ^ e) => p ∣ y.val)).card : ℤ) := by
    exact_mod_cast (sum_sqCountMod_multiples_of_p hp he).trans (card_multiples_of_p hp he).symm
  -- Fiber over `y₂ = (gMulModP p e w z₂).2`: for EVERY `y₂`, `∑_{w ∈ F(y₂)} sqCount(Im₁(w)) = F(y₂).card`!
  have hfiber : ∀ y₂ : ZMod (p ^ e),
      (∑ w ∈ (validWModP' p e z₁ z₂).filter (fun w => (gMulModP p e w z₂).2 = y₂),
        (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ)) =
      (((validWModP' p e z₁ z₂).filter (fun w => (gMulModP p e w z₂).2 = y₂)).card : ℤ) := by
    intro y₂
    set F := (validWModP' p e z₁ z₂).filter (fun w => (gMulModP p e w z₂).2 = y₂)
    let invW : ZMod (p ^ e) → ZMod (p ^ e) × ZMod (p ^ e) := fun y₁ =>
      (((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
          (y₂ * (z₁.re : ZMod (p ^ e)) - y₁ * (z₂.re : ZMod (p ^ e))),
       ((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
          (y₁ * (z₂.im : ZMod (p ^ e)) - y₂ * (z₁.im : ZMod (p ^ e))))
    have hinv_im1 : ∀ y₁ : ZMod (p ^ e), (gMulModP p e (invW y₁) z₁).2 = y₁ := by
      intro y₁
      unfold gMulModP invW
      have h1 : ((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
          (y₂ * (z₁.re : ZMod (p ^ e)) - y₁ * (z₂.re : ZMod (p ^ e))) * (z₁.im : ZMod (p ^ e)) +
          ((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
          (y₁ * (z₂.im : ZMod (p ^ e)) - y₂ * (z₁.im : ZMod (p ^ e))) * (z₁.re : ZMod (p ^ e)) =
          (((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
            ((z₁.re : ZMod (p ^ e)) * (z₂.im : ZMod (p ^ e)) -
             (z₁.im : ZMod (p ^ e)) * (z₂.re : ZMod (p ^ e)))) * y₁ := by ring
      rw [h1, hΔ_eq, Units.inv_mul, one_mul]
    have hinv_im2 : ∀ y₁ : ZMod (p ^ e), (gMulModP p e (invW y₁) z₂).2 = y₂ := by
      intro y₁
      unfold gMulModP invW
      have h1 : ((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
          (y₂ * (z₁.re : ZMod (p ^ e)) - y₁ * (z₂.re : ZMod (p ^ e))) * (z₂.im : ZMod (p ^ e)) +
          ((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
          (y₁ * (z₂.im : ZMod (p ^ e)) - y₂ * (z₁.im : ZMod (p ^ e))) * (z₂.re : ZMod (p ^ e)) =
          (((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
            ((z₁.re : ZMod (p ^ e)) * (z₂.im : ZMod (p ^ e)) -
             (z₁.im : ZMod (p ^ e)) * (z₂.re : ZMod (p ^ e)))) * y₂ := by ring
      rw [h1, hΔ_eq, Units.inv_mul, one_mul]
    have hinv_left : ∀ w : ZMod (p ^ e) × ZMod (p ^ e),
        (gMulModP p e w z₂).2 = y₂ → invW (gMulModP p e w z₁).2 = w := by
      intro w hw2
      unfold invW
      rw [← hw2]
      unfold gMulModP
      ext
      · have h1 : ((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
            ((w.1 * (z₂.im : ZMod (p ^ e)) + w.2 * (z₂.re : ZMod (p ^ e))) * (z₁.re : ZMod (p ^ e)) -
             (w.1 * (z₁.im : ZMod (p ^ e)) + w.2 * (z₁.re : ZMod (p ^ e))) * (z₂.re : ZMod (p ^ e))) =
            (((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
              ((z₁.re : ZMod (p ^ e)) * (z₂.im : ZMod (p ^ e)) -
               (z₁.im : ZMod (p ^ e)) * (z₂.re : ZMod (p ^ e)))) * w.1 := by ring
        rw [h1, hΔ_eq, Units.inv_mul, one_mul]
      · have h2 : ((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
            ((w.1 * (z₁.im : ZMod (p ^ e)) + w.2 * (z₁.re : ZMod (p ^ e))) * (z₂.im : ZMod (p ^ e)) -
             (w.1 * (z₂.im : ZMod (p ^ e)) + w.2 * (z₂.re : ZMod (p ^ e))) * (z₁.im : ZMod (p ^ e))) =
            (((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
              ((z₁.re : ZMod (p ^ e)) * (z₂.im : ZMod (p ^ e)) -
               (z₁.im : ZMod (p ^ e)) * (z₂.re : ZMod (p ^ e)))) * w.2 := by ring
        rw [h2, hΔ_eq, Units.inv_mul, one_mul]
    set S := Finset.univ.filter (fun y₁ : ZMod (p ^ e) => invW y₁ ∈ validWModP' p e z₁ z₂)
    have hbij_sum : (∑ w ∈ F, (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ)) =
        ∑ y₁ ∈ S, (sqCountMod (p ^ e) y₁ : ℤ) := by
      refine Finset.sum_bij (fun w _ => (gMulModP p e w z₁).2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwV, hw2⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rwa [hinv_left w hw2]⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        rw [← hinv_left w₁ (Finset.mem_filter.mp hw₁).2,
            ← hinv_left w₂ (Finset.mem_filter.mp hw₂).2, heq]
      · intro y₁ hy₁
        have hv : invW y₁ ∈ validWModP' p e z₁ z₂ := (Finset.mem_filter.mp hy₁).2
        exact ⟨invW y₁, Finset.mem_filter.mpr ⟨hv, hinv_im2 y₁⟩, hinv_im1 y₁⟩
    have hbij_card : F.card = S.card := by
      refine Finset.card_bij (fun w _ => (gMulModP p e w z₁).2) ?_ ?_ ?_
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwV, hw2⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rwa [hinv_left w hw2]⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        rw [← hinv_left w₁ (Finset.mem_filter.mp hw₁).2,
            ← hinv_left w₂ (Finset.mem_filter.mp hw₂).2, heq]
      · intro y₁ hy₁
        have hv : invW y₁ ∈ validWModP' p e z₁ z₂ := (Finset.mem_filter.mp hy₁).2
        exact ⟨invW y₁, Finset.mem_filter.mpr ⟨hv, hinv_im2 y₁⟩, hinv_im1 y₁⟩
    rw [hbij_sum, hbij_card]
    -- Split `S` into units (`¬ p ∣ y₁.val`) and multiples of `p` (`p ∣ y₁.val`)!
    -- Show `y₁ ∈ S` depends ONLY on whether `p ∣ y₁.val`!
    have hS_const_on_units : ∀ y₁ y₁' : ZMod (p ^ e),
        ¬ p ∣ y₁.val → ¬ p ∣ y₁'.val → (y₁ ∈ S ↔ y₁' ∈ S) := by
      intro y₁ y₁' hy1 hy1'
      -- On units `¬ p ∣ y₁.val`: `invW y₁` is ALWAYS primitive mod `p` (since `(invW y₁ * z₁).2 = y₁`),
      -- `invW y₁ * z₁` is ALWAYS primitive mod `p` (its `.2` is `y₁`),
      -- and `invW y₁ * z₂` is primitive mod `p` iff `¬ (p ∣ y₂.val ∧ (p : ℤ) ∣ z₂.norm)`!
      have hchar : ∀ y : ZMod (p ^ e), ¬ p ∣ y.val →
          (y ∈ S ↔ ¬ (p ∣ y₂.val ∧ (p : ℤ) ∣ z₂.norm)) := by
        intro y hy
        simp only [S, validWModP', Finset.mem_filter, Finset.mem_univ, true_and]
        have hprim_z1 : isPrimModP p e (gMulModP p e (invW y) z₁) := by
          unfold isPrimModP; rw [hinv_im1 y]; intro h; exact hy h.2
        have hprim_w : isPrimModP p e (invW y) := by
          intro hpw
          apply hy
          rw [← hinv_im1 y]
          unfold gMulModP
          have h1 : ZMod.castHom hdvd (ZMod p) (invW y).1 = 0 := (p_dvd_zmod_val_iff he _).mp hpw.1
          have h2 : ZMod.castHom hdvd (ZMod p) (invW y).2 = 0 := (p_dvd_zmod_val_iff he _).mp hpw.2
          rw [p_dvd_zmod_val_iff he]
          simp only [map_add, map_mul, h1, h2, zero_mul]
          ring
        have hprim_z2_iff : isPrimModP p e (gMulModP p e (invW y) z₂) ↔
            ¬ (p ∣ y₂.val ∧ (p : ℤ) ∣ z₂.norm) := by
          unfold isPrimModP
          rw [hinv_im2 y]
          by_cases hy2 : p ∣ y₂.val
          · -- Compute `Δ * (invW y * z₂).1 = y₂ * (z₁·z₂) - y * z₂.norm`!
            have hr2_id : (Δu : ZMod (p ^ e)) * (gMulModP p e (invW y) z₂).1 =
                y₂ * ((z₁.re : ZMod (p ^ e)) * (z₂.re : ZMod (p ^ e)) +
                      (z₁.im : ZMod (p ^ e)) * (z₂.im : ZMod (p ^ e))) -
                y * (z₂.norm : ZMod (p ^ e)) := by
              unfold gMulModP invW
              have hzn : (z₂.norm : ZMod (p ^ e)) =
                  (z₂.re : ZMod (p ^ e)) ^ 2 + (z₂.im : ZMod (p ^ e)) ^ 2 := by
                rw [gnorm_eq]; push_cast; ring
              rw [hzn]
              have hmul : (Δu : ZMod (p ^ e)) *
                  (((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
                    (y₂ * (z₁.re : ZMod (p ^ e)) - y * (z₂.re : ZMod (p ^ e))) * (z₂.re : ZMod (p ^ e)) -
                   ((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) *
                    (y * (z₂.im : ZMod (p ^ e)) - y₂ * (z₁.im : ZMod (p ^ e))) * (z₂.im : ZMod (p ^ e))) =
                  ((Δu : ZMod (p ^ e)) * ((Δu⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e))) *
                  ((y₂ * (z₁.re : ZMod (p ^ e)) - y * (z₂.re : ZMod (p ^ e))) * (z₂.re : ZMod (p ^ e)) -
                   (y * (z₂.im : ZMod (p ^ e)) - y₂ * (z₁.im : ZMod (p ^ e))) * (z₂.im : ZMod (p ^ e))) := by ring
              rw [hmul, Units.mul_inv, one_mul]; ring
            have hcast_r2 := congrArg (ZMod.castHom hdvd (ZMod p)) hr2_id
            have hy2_0 : ZMod.castHom hdvd (ZMod p) y₂ = 0 := (p_dvd_zmod_val_iff he y₂).mp hy2
            have hy_ne0 : ZMod.castHom hdvd (ZMod p) y ≠ 0 := mt (p_dvd_zmod_val_iff he y).mpr hy
            have hΔ_ne0 : ZMod.castHom hdvd (ZMod p) (Δu : ZMod (p ^ e)) ≠ 0 := by
              intro h0
              have h1 := congrArg (ZMod.castHom hdvd (ZMod p)) Δu.mul_inv
              rw [map_mul, map_one, h0, zero_mul] at h1
              exact zero_ne_one h1
            simp only [map_mul, map_sub, hy2_0, zero_mul, zero_sub] at hcast_r2
            have hr2_iff : p ∣ (gMulModP p e (invW y) z₂).1.val ↔ (p : ℤ) ∣ z₂.norm := by
              rw [p_dvd_zmod_val_iff he, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
              have hzn_cast : ZMod.castHom hdvd (ZMod p) (z₂.norm : ZMod (p ^ e)) = (z₂.norm : ZMod p) := by
                simp
              rw [hzn_cast] at hcast_r2
              constructor
              · intro hr0
                rw [hr0, mul_zero] at hcast_r2
                have h0 : ZMod.castHom hdvd (ZMod p) y * (z₂.norm : ZMod p) = 0 :=
                  neg_eq_zero.mp hcast_r2.symm
                exact (mul_eq_zero.mp h0).resolve_left hy_ne0
              · intro hz0
                rw [hz0, mul_zero, neg_zero] at hcast_r2
                exact (mul_eq_zero.mp hcast_r2).resolve_left hΔ_ne0
            simp [hy2, hr2_iff]
          · simp [hy2]
        simp only [hprim_w, hprim_z1, true_and, hprim_z2_iff]
      rw [hchar y₁ hy1, hchar y₁' hy1']
    have hS_const_on_mults : ∀ y₁ y₁' : ZMod (p ^ e),
        p ∣ y₁.val → p ∣ y₁'.val → (y₁ ∈ S ↔ y₁' ∈ S) := by
      intro y₁ y₁' hy1 hy1'
      have hcast1 : ZMod.castHom hdvd (ZMod p) y₁ = 0 := (p_dvd_zmod_val_iff he y₁).mp hy1
      have hcast1' : ZMod.castHom hdvd (ZMod p) y₁' = 0 := (p_dvd_zmod_val_iff he y₁').mp hy1'
      have hinv_eq : ZMod.castHom hdvd (ZMod p) (invW y₁).1 = ZMod.castHom hdvd (ZMod p) (invW y₁').1 ∧
          ZMod.castHom hdvd (ZMod p) (invW y₁).2 = ZMod.castHom hdvd (ZMod p) (invW y₁').2 := by
        unfold invW
        constructor <;> simp only [map_mul, map_sub, hcast1, hcast1']
      have hprim_mod : ∀ u v : ZMod (p ^ e) × ZMod (p ^ e),
          ZMod.castHom hdvd (ZMod p) u.1 = ZMod.castHom hdvd (ZMod p) v.1 →
          ZMod.castHom hdvd (ZMod p) u.2 = ZMod.castHom hdvd (ZMod p) v.2 →
          (isPrimModP p e u ↔ isPrimModP p e v) := by
        intro u v h1 h2; unfold isPrimModP
        rw [p_dvd_zmod_val_iff he, p_dvd_zmod_val_iff he, p_dvd_zmod_val_iff he,
            p_dvd_zmod_val_iff he, h1, h2]
      have hmul_eq : ∀ z : GaussianInt,
          ZMod.castHom hdvd (ZMod p) (gMulModP p e (invW y₁) z).1 =
            ZMod.castHom hdvd (ZMod p) (gMulModP p e (invW y₁') z).1 ∧
          ZMod.castHom hdvd (ZMod p) (gMulModP p e (invW y₁) z).2 =
            ZMod.castHom hdvd (ZMod p) (gMulModP p e (invW y₁') z).2 := by
        intro z; unfold gMulModP
        exact ⟨by simp only [map_sub, map_mul, hinv_eq.1, hinv_eq.2],
               by simp only [map_add, map_mul, hinv_eq.1, hinv_eq.2]⟩
      simp only [S, validWModP', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hprim_mod _ _ hinv_eq.1 hinv_eq.2,
          hprim_mod _ _ (hmul_eq z₁).1 (hmul_eq z₁).2,
          hprim_mod _ _ (hmul_eq z₂).1 (hmul_eq z₂).2]
    -- Split `S` into `S_u = S ∩ {units}` and `S_m = S ∩ {multiples of p}`!
    set S_u := S.filter (fun y₁ => ¬ p ∣ y₁.val)
    set S_m := S.filter (fun y₁ => p ∣ y₁.val)
    have hsplit_S : (∑ y₁ ∈ S, (sqCountMod (p ^ e) y₁ : ℤ)) =
        (∑ y₁ ∈ S_u, (sqCountMod (p ^ e) y₁ : ℤ)) + (∑ y₁ ∈ S_m, (sqCountMod (p ^ e) y₁ : ℤ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun y₁ => ¬ p ∣ y₁.val)]
      congr 1; apply Finset.sum_congr (by ext y; simp [S_m]) (fun _ _ => rfl)
    have hcard_S : (S.card : ℤ) = (S_u.card : ℤ) + (S_m.card : ℤ) := by
      have h1 := Finset.card_filter_add_card_filter_not (s := S) (p := fun y₁ => ¬ p ∣ y₁.val)
      have h2 : S.filter (fun y₁ => ¬ ¬ p ∣ y₁.val) = S_m := by ext y; simp [S_m]
      rw [h2] at h1; exact_mod_cast h1.symm
    have hU : (∑ y₁ ∈ S_u, (sqCountMod (p ^ e) y₁ : ℤ)) = (S_u.card : ℤ) := by
      by_cases hne : S_u.Nonempty
      · rcases hne with ⟨y0, hy0⟩
        rcases Finset.mem_filter.mp hy0 with ⟨hy0S, hy0u⟩
        have hEq : S_u = Finset.univ.filter (fun y : ZMod (p ^ e) => ¬ p ∣ y.val) := by
          ext y; simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun hy => ⟨(hS_const_on_units y0 y hy0u hy).mp hy0S, hy⟩⟩
        rw [hEq, hsum_units]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hM : (∑ y₁ ∈ S_m, (sqCountMod (p ^ e) y₁ : ℤ)) = (S_m.card : ℤ) := by
      by_cases hne : S_m.Nonempty
      · rcases hne with ⟨y0, hy0⟩
        rcases Finset.mem_filter.mp hy0 with ⟨hy0S, hy0m⟩
        have hEq : S_m = Finset.univ.filter (fun y : ZMod (p ^ e) => p ∣ y.val) := by
          ext y; simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun hy => ⟨(hS_const_on_mults y0 y hy0m hy).mp hy0S, hy⟩⟩
        rw [hEq, hsum_mults]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    rw [hsplit_S, hcard_S, hU, hM]
  -- Now sum over `y₂ ∈ ZMod (p^e)` weighted by `sqCountMod (p^e) y₂`!
  have hS2_fib : localS2 p e z₁ z₂ =
      ∑ y₂ : ZMod (p ^ e), (sqCountMod (p ^ e) y₂ : ℤ) *
        ∑ w ∈ (validWModP' p e z₁ z₂).filter (fun w => (gMulModP p e w z₂).2 = y₂),
          (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ) := by
    unfold localS2
    rw [← Finset.sum_fiberwise_of_maps_to (s := validWModP' p e z₁ z₂) (t := Finset.univ)
      (g := fun w => (gMulModP p e w z₂).2) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [(Finset.mem_filter.mp hw).2, mul_comm]
  have hS1b_fib : localS1b p e z₁ z₂ =
      ∑ y₂ : ZMod (p ^ e), (sqCountMod (p ^ e) y₂ : ℤ) *
        (((validWModP' p e z₁ z₂).filter (fun w => (gMulModP p e w z₂).2 = y₂)).card : ℤ) := by
    unfold localS1b
    rw [← Finset.sum_fiberwise_of_maps_to (s := validWModP' p e z₁ z₂) (t := Finset.univ)
      (g := fun w => (gMulModP p e w z₂).2) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    have hcongr : ∀ w ∈ (validWModP' p e z₁ z₂).filter (fun w => (gMulModP p e w z₂).2 = y₂),
        (sqCountMod (p ^ e) (gMulModP p e w z₂).2 : ℤ) = (sqCountMod (p ^ e) y₂ : ℤ) := by
      intro w hw; rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hz₂_prim : ¬ ((p : ℤ) ∣ z₂.re ∧ (p : ℤ) ∣ z₂.im) := by
    rintro ⟨h1, h2⟩
    apply hndvd
    unfold gCross
    exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
  rw [hS2_fib]
  have hrew : (∑ y₂ : ZMod (p ^ e), (sqCountMod (p ^ e) y₂ : ℤ) *
        ∑ w ∈ (validWModP' p e z₁ z₂).filter (fun w => (gMulModP p e w z₂).2 = y₂),
          (sqCountMod (p ^ e) (gMulModP p e w z₁).2 : ℤ)) =
      ∑ y₂ : ZMod (p ^ e), (sqCountMod (p ^ e) y₂ : ℤ) *
        (((validWModP' p e z₁ z₂).filter (fun w => (gMulModP p e w z₂).2 = y₂)).card : ℤ) :=
    Finset.sum_congr rfl (fun y₂ _ => by rw [hfiber y₂])
  rw [hrew, ← hS1b_fib]
  exact localS1b_eq_localS0 hp hodd he hz₂_prim

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
