import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace WangZeroDetShell

private lemma fiber_decomp {s₁ s₂ : ℕ} {j₁ j₂ : ℤ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hdet : j₂ * (s₁ : ℤ) = j₁ * (s₂ : ℤ)) :
    let g := Nat.gcd s₁ s₂
    let l₁ := s₁ / g
    let l₂ := s₂ / g
    let t := j₁ / (l₁ : ℤ)
    0 < g ∧ g * l₁ = s₁ ∧ g * l₂ = s₂ ∧ 0 < l₁ ∧ 0 < l₂ ∧
      j₁ = t * (l₁ : ℤ) ∧ j₂ = t * (l₂ : ℤ) := by
  intro g l₁ l₂ t
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s₂ hs₁
  have hgl₁ : g * l₁ = s₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left s₁ s₂)
  have hgl₂ : g * l₂ = s₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right s₁ s₂)
  have hl₁ : 0 < l₁ := Nat.div_pos (Nat.gcd_le_left s₂ hs₁) hg
  have hl₂ : 0 < l₂ := Nat.div_pos (Nat.gcd_le_right s₁ hs₂) hg
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hl₁0 : (l₁ : ℤ) ≠ 0 := by exact_mod_cast hl₁.ne'
  have hs₁Z : (s₁ : ℤ) = (g : ℤ) * (l₁ : ℤ) := by exact_mod_cast hgl₁.symm
  have hs₂Z : (s₂ : ℤ) = (g : ℤ) * (l₂ : ℤ) := by exact_mod_cast hgl₂.symm
  have hdet' : j₂ * (l₁ : ℤ) = j₁ * (l₂ : ℤ) := by
    apply mul_left_cancel₀ hg0
    calc (g : ℤ) * (j₂ * (l₁ : ℤ)) = j₂ * ((g : ℤ) * (l₁ : ℤ)) := by ring
      _ = j₂ * (s₁ : ℤ) := by rw [← hs₁Z]
      _ = j₁ * (s₂ : ℤ) := hdet
      _ = j₁ * ((g : ℤ) * (l₂ : ℤ)) := by rw [hs₂Z]
      _ = (g : ℤ) * (j₁ * (l₂ : ℤ)) := by ring
  have hcop : l₁.Coprime l₂ := Nat.coprime_div_gcd_div_gcd hg
  have hgcd : Int.gcd (l₁ : ℤ) (l₂ : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hcop
  have hdvd : (l₁ : ℤ) ∣ j₁ * (l₂ : ℤ) := ⟨j₂, by rw [← hdet', mul_comm]⟩
  have hdvd₁ : (l₁ : ℤ) ∣ j₁ := Int.dvd_of_dvd_mul_left_of_gcd_one hdvd hgcd
  have hj₁ : j₁ = t * (l₁ : ℤ) := by
    have h := Int.mul_ediv_cancel' hdvd₁
    dsimp only [t]; linarith [mul_comm (l₁ : ℤ) (j₁ / (l₁ : ℤ))]
  have hj₂ : j₂ = t * (l₂ : ℤ) := by
    apply mul_right_cancel₀ hl₁0
    calc j₂ * (l₁ : ℤ) = j₁ * (l₂ : ℤ) := hdet'
      _ = (t * (l₁ : ℤ)) * (l₂ : ℤ) := by rw [hj₁]
      _ = (t * (l₂ : ℤ)) * (l₁ : ℤ) := by ring
  exact ⟨hg, hgl₁, hgl₂, hl₁, hl₂, hj₁, hj₂⟩

private lemma int_eq_of_natAbs_and_pos {a b : ℤ}
    (_ha : a ≠ 0) (_hb : b ≠ 0)
    (habs : a.natAbs = b.natAbs) (hpos : decide (0 < a) = decide (0 < b)) :
    a = b := by
  have hiff : (0 < a) ↔ (0 < b) := by
    simpa only [decide_eq_decide] using hpos
  omega

private lemma term_mul_le (S G J g : ℕ) (hS : 0 < S) (hG : 0 < G) (hGg : G ≤ g) :
    ((2 * S / g) * (2 * S / g) * ((g * J / S) * 2)) * G ≤ 8 * J * S := by
  have hg : 0 < g := Nat.lt_of_lt_of_le hG hGg
  have hgs : 0 < g * S := Nat.mul_pos hg hS
  have h1 : (2 * S / g) * g ≤ 2 * S := Nat.div_mul_le_self (2 * S) g
  have h2 : (g * J / S) * S ≤ g * J := Nat.div_mul_le_self (g * J) S
  have hmul : (((2 * S / g) * (2 * S / g) * ((g * J / S) * 2)) * g) * (g * S) ≤
      (8 * J * S) * (g * S) := by
    calc (((2 * S / g) * (2 * S / g) * ((g * J / S) * 2)) * g) * (g * S)
        = 2 * ((2 * S / g) * g) * ((2 * S / g) * g) * ((g * J / S) * S) := by ring
      _ ≤ 2 * (2 * S) * (2 * S) * (g * J) := by
          gcongr
      _ = (8 * J * S) * (g * S) := by ring
  have hle_g : ((2 * S / g) * (2 * S / g) * ((g * J / S) * 2)) * g ≤ 8 * J * S :=
    Nat.le_of_mul_le_mul_right hmul hgs
  exact (Nat.mul_le_mul_left _ hGg).trans hle_g

end WangZeroDetShell

theorem Conjectures.Goldbach.AlpogeWangLichtmanZeroDeterminantShell : (by
  classical
  exact
    ∀ (S G J : ℕ), 0 < S → 0 < G →
      let side := Finset.Ioc S (2*S)
      let freq := (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0
      let shell := ((side.product side).product (freq.product freq)).filter
        (fun a =>
          let g := Nat.gcd a.1.1 a.1.2
          G ≤ g ∧ g < 2*G ∧
            a.2.2 * (a.1.1 : ℤ) = a.2.1 * (a.1.2 : ℤ))
      shell.card ≤ 16*J*S) := by
  classical
  intro S G J hS hG side freq shell
  let target : Finset (Σ _ : ℕ, ((ℕ × ℕ) × (ℕ × Bool))) :=
    (Finset.Ico G (2 * G)).sigma fun g =>
      ((Finset.Icc 1 (2 * S / g)) ×ˢ (Finset.Icc 1 (2 * S / g))) ×ˢ
        ((Finset.Icc 1 (g * J / S)) ×ˢ (Finset.univ : Finset Bool))
  let φ : ((ℕ × ℕ) × (ℤ × ℤ)) → Σ _ : ℕ, ((ℕ × ℕ) × (ℕ × Bool)) := fun a =>
    let g := Nat.gcd a.1.1 a.1.2
    let l₁ := a.1.1 / g
    let l₂ := a.1.2 / g
    let t := a.2.1 / (l₁ : ℤ)
    ⟨g, ((l₁, l₂), (t.natAbs, decide (0 < t)))⟩
  have hmaps : Set.MapsTo φ (shell : Set ((ℕ × ℕ) × (ℤ × ℤ)))
      (target : Set (Σ _ : ℕ, ((ℕ × ℕ) × (ℕ × Bool)))) := by
    intro a ha
    change a ∈ shell at ha
    change φ a ∈ target
    have hmem := Finset.mem_filter.mp ha
    have hprod := Finset.mem_product.mp hmem.1
    have hside := Finset.mem_product.mp hprod.1
    have hfreq := Finset.mem_product.mp hprod.2
    have hs₁ : S < a.1.1 ∧ a.1.1 ≤ 2 * S := Finset.mem_Ioc.mp hside.1
    have hs₂ : S < a.1.2 ∧ a.1.2 ≤ 2 * S := Finset.mem_Ioc.mp hside.2
    have hj₁_ne : a.2.1 ≠ 0 := (Finset.mem_erase.mp hfreq.1).1
    have hj₁_icc : -(J : ℤ) ≤ a.2.1 ∧ a.2.1 ≤ (J : ℤ) :=
      Finset.mem_Icc.mp (Finset.mem_erase.mp hfreq.1).2
    obtain ⟨hGg, hg2G, hdet⟩ := hmem.2
    obtain ⟨hg, hgl₁, hgl₂, hl₁, hl₂, hj₁_eq, _⟩ :=
      WangZeroDetShell.fiber_decomp (lt_trans hS hs₁.1) (lt_trans hS hs₂.1) hdet
    dsimp only [φ, target]
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_Ico.mpr ⟨hGg, hg2G⟩, ?_⟩
    dsimp only
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
    refine ⟨⟨Finset.mem_Icc.mpr ⟨hl₁, ?_⟩, Finset.mem_Icc.mpr ⟨hl₂, ?_⟩⟩,
      ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩⟩
    · exact (Nat.le_div_iff_mul_le hg).mpr (by rw [mul_comm, hgl₁]; exact hs₁.2)
    · exact (Nat.le_div_iff_mul_le hg).mpr (by rw [mul_comm, hgl₂]; exact hs₂.2)
    · have ht0 : a.2.1 / ((a.1.1 / Nat.gcd a.1.1 a.1.2 : ℕ) : ℤ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hj₁_eq; exact hj₁_ne hj₁_eq
      exact Int.natAbs_pos.mpr ht0
    · set g := Nat.gcd a.1.1 a.1.2
      set l₁ := a.1.1 / g
      set t := a.2.1 / (l₁ : ℤ)
      have habs_le : a.2.1.natAbs ≤ J := by omega
      have hmul_abs : t.natAbs * l₁ ≤ J := by
        have h1 : a.2.1.natAbs = t.natAbs * l₁ := by
          rw [hj₁_eq, Int.natAbs_mul, Int.natAbs_natCast]
        omega
      have hle_gJ : t.natAbs * S ≤ g * J := by
        calc t.natAbs * S ≤ t.natAbs * a.1.1 := Nat.mul_le_mul_left _ (le_of_lt hs₁.1)
          _ = t.natAbs * (g * l₁) := by rw [← hgl₁]
          _ = g * (t.natAbs * l₁) := by ring
          _ ≤ g * J := Nat.mul_le_mul_left g hmul_abs
      exact (Nat.le_div_iff_mul_le hS).mpr hle_gJ
  have hinj : (shell : Set ((ℕ × ℕ) × (ℤ × ℤ))).InjOn φ := by
    intro a ha b hb hab
    change a ∈ shell at ha
    change b ∈ shell at hb
    have hma := Finset.mem_filter.mp ha
    have hmb := Finset.mem_filter.mp hb
    have hsa := Finset.mem_product.mp (Finset.mem_product.mp hma.1).1
    have hsb := Finset.mem_product.mp (Finset.mem_product.mp hmb.1).1
    have hfa := Finset.mem_product.mp (Finset.mem_product.mp hma.1).2
    have hfb := Finset.mem_product.mp (Finset.mem_product.mp hmb.1).2
    have hsa1 := Finset.mem_Ioc.mp hsa.1
    have hsa2 := Finset.mem_Ioc.mp hsa.2
    have hsb1 := Finset.mem_Ioc.mp hsb.1
    have hsb2 := Finset.mem_Ioc.mp hsb.2
    have hja1_ne : a.2.1 ≠ 0 := (Finset.mem_erase.mp hfa.1).1
    have hjb1_ne : b.2.1 ≠ 0 := (Finset.mem_erase.mp hfb.1).1
    obtain ⟨_, hagl₁, hagl₂, _, _, haj₁, haj₂⟩ :=
      WangZeroDetShell.fiber_decomp (lt_trans hS hsa1.1) (lt_trans hS hsa2.1) hma.2.2.2
    obtain ⟨_, hbgl₁, hbgl₂, _, _, hbj₁, hbj₂⟩ :=
      WangZeroDetShell.fiber_decomp (lt_trans hS hsb1.1) (lt_trans hS hsb2.1) hmb.2.2.2
    have hfst : Nat.gcd a.1.1 a.1.2 = Nat.gcd b.1.1 b.1.2 := congrArg Sigma.fst hab
    have hsnd : ((a.1.1 / Nat.gcd a.1.1 a.1.2, a.1.2 / Nat.gcd a.1.1 a.1.2),
        ((a.2.1 / ((a.1.1 / Nat.gcd a.1.1 a.1.2 : ℕ) : ℤ)).natAbs,
          decide (0 < a.2.1 / ((a.1.1 / Nat.gcd a.1.1 a.1.2 : ℕ) : ℤ)))) =
        ((b.1.1 / Nat.gcd b.1.1 b.1.2, b.1.2 / Nat.gcd b.1.1 b.1.2),
        ((b.2.1 / ((b.1.1 / Nat.gcd b.1.1 b.1.2 : ℕ) : ℤ)).natAbs,
          decide (0 < b.2.1 / ((b.1.1 / Nat.gcd b.1.1 b.1.2 : ℕ) : ℤ)))) :=
      congrArg Sigma.snd hab
    have hl₁_eq : a.1.1 / Nat.gcd a.1.1 a.1.2 = b.1.1 / Nat.gcd b.1.1 b.1.2 :=
      congrArg (fun x => x.1.1) hsnd
    have hl₂_eq : a.1.2 / Nat.gcd a.1.1 a.1.2 = b.1.2 / Nat.gcd b.1.1 b.1.2 :=
      congrArg (fun x => x.1.2) hsnd
    have habs_eq : (a.2.1 / ((a.1.1 / Nat.gcd a.1.1 a.1.2 : ℕ) : ℤ)).natAbs =
        (b.2.1 / ((b.1.1 / Nat.gcd b.1.1 b.1.2 : ℕ) : ℤ)).natAbs :=
      congrArg (fun x => x.2.1) hsnd
    have hpos_eq : decide (0 < a.2.1 / ((a.1.1 / Nat.gcd a.1.1 a.1.2 : ℕ) : ℤ)) =
        decide (0 < b.2.1 / ((b.1.1 / Nat.gcd b.1.1 b.1.2 : ℕ) : ℤ)) :=
      congrArg (fun x => x.2.2) hsnd
    have hta_ne : a.2.1 / ((a.1.1 / Nat.gcd a.1.1 a.1.2 : ℕ) : ℤ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at haj₁; exact hja1_ne haj₁
    have htb_ne : b.2.1 / ((b.1.1 / Nat.gcd b.1.1 b.1.2 : ℕ) : ℤ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hbj₁; exact hjb1_ne hbj₁
    have ht_eq := WangZeroDetShell.int_eq_of_natAbs_and_pos hta_ne htb_ne habs_eq hpos_eq
    have hs₁_eq : a.1.1 = b.1.1 := by rw [← hagl₁, ← hbgl₁, hl₁_eq, hfst]
    have hs₂_eq : a.1.2 = b.1.2 := by rw [← hagl₂, ← hbgl₂, hl₂_eq, hfst]
    have hj₁_eq : a.2.1 = b.2.1 := by rw [haj₁, hbj₁, ht_eq, hl₁_eq]
    have hj₂_eq : a.2.2 = b.2.2 := by rw [haj₂, hbj₂, ht_eq, hl₂_eq]
    exact Prod.ext (Prod.ext hs₁_eq hs₂_eq) (Prod.ext hj₁_eq hj₂_eq)
  have hcard_le : shell.card ≤ target.card := Finset.card_le_card_of_injOn φ hmaps hinj
  have htarget_card : target.card =
      ∑ g ∈ Finset.Ico G (2 * G), (2 * S / g) * (2 * S / g) * ((g * J / S) * 2) := by
    dsimp only [target]
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Finset.card_univ, Fintype.card_bool]
  have hsum_mul : target.card * G ≤ (8 * J * S) * G := by
    rw [htarget_card, Finset.sum_mul]
    calc ∑ g ∈ Finset.Ico G (2 * G),
            ((2 * S / g) * (2 * S / g) * ((g * J / S) * 2)) * G
        ≤ ∑ _g ∈ Finset.Ico G (2 * G), 8 * J * S :=
          Finset.sum_le_sum fun g hg =>
            WangZeroDetShell.term_mul_le S G J g hS hG (Finset.mem_Ico.mp hg).1
      _ = (Finset.Ico G (2 * G)).card * (8 * J * S) := by simp [Finset.sum_const]
      _ = (8 * J * S) * G := by
          rw [Nat.card_Ico, show 2 * G - G = G by omega, mul_comm]
  have htarget_le : target.card ≤ 8 * J * S := Nat.le_of_mul_le_mul_right hsum_mul hG
  calc shell.card ≤ target.card := hcard_le
    _ ≤ 8 * J * S := htarget_le
    _ ≤ 16 * J * S := by nlinarith
