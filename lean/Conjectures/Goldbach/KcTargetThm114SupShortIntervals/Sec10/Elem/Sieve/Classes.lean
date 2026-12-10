import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Basic
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Elem.Sieve.MertensUp

/-! Block (d), KTd: the residue classes of the upper-bound sieve for the pair
`(q, N - a q)` (proof of Proposition 8.5).  For the shifted variable `t = q - u` the
excluded classes modulo a prime `l` are `t + u ≡ 0` and `a (t + u) ≡ N`. -/

namespace KcSec10.SievePair

open Finset KcSec10.SieveMertens

/-- The excluded classes modulo `l`. -/
noncomputable def Cls (N a u l : ℕ) : Finset ℕ :=
  (Finset.range l).filter (fun c => (((c + u : ℕ) : ZMod l) = 0 ∨
    ((a * (c + u) : ℕ) : ZMod l) = (N : ZMod l)))

/-- The number of excluded classes. -/
noncomputable def rho (N a u l : ℕ) : ℕ := (Cls N a u l).card

/-- The admissibility of the multiplier: its prime factors exceed `2` and do not divide `N`. -/
def Adm (N a : ℕ) : Prop := a ≠ 0 ∧ ∀ p ∈ a.primeFactors, 2 < p ∧ ¬ p ∣ N

lemma cls_lt {N a u l c : ℕ} (h : c ∈ Cls N a u l) : c < l :=
  Finset.mem_range.mp (Finset.mem_filter.mp h).1

lemma cast_inj_of_lt {l c c' : ℕ} (hc : c < l) (hc' : c' < l)
    (h : (c : ZMod l) = (c' : ZMod l)) : c = c' := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h

lemma not_dvd_a_or_N {N a l : ℕ} (hA : Adm N a) (hl : l.Prime) :
    ¬ (l ∣ a ∧ l ∣ N) := by
  rintro ⟨h1, h2⟩
  have hmem : l ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hl, h1, hA.1⟩
  exact (hA.2 l hmem).2 h2

lemma rho_le_two {N a u l : ℕ} (hA : Adm N a) (hl : l.Prime) : rho N a u l ≤ 2 := by
  haveI := Fact.mk hl
  set A0 := (Finset.range l).filter (fun c => (((c + u : ℕ) : ZMod l) = 0))
  set A1 := (Finset.range l).filter (fun c => ((a * (c + u) : ℕ) : ZMod l) = (N : ZMod l))
  have hsub : Cls N a u l ⊆ A0 ∪ A1 := by
    intro c hc
    simp only [Cls, Finset.mem_filter] at hc
    rcases hc.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc.1, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc.1, h⟩)
  have h0 : A0.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro c hc c' hc'
    simp only [A0, Finset.mem_filter, Finset.mem_range] at hc hc'
    apply cast_inj_of_lt hc.1 hc'.1
    have e1 := hc.2
    have e2 := hc'.2
    push_cast at e1 e2
    have : (c : ZMod l) + u = (c' : ZMod l) + u := by rw [e1, e2]
    exact add_right_cancel this
  have h1 : A1.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro c hc c' hc'
    simp only [A1, Finset.mem_filter, Finset.mem_range] at hc hc'
    have e1 := hc.2
    have e2 := hc'.2
    push_cast at e1 e2
    by_cases ha : (a : ZMod l) = 0
    · exfalso
      rw [ha, zero_mul] at e1
      apply not_dvd_a_or_N hA hl
      exact ⟨(ZMod.natCast_eq_zero_iff a l).mp ha, (ZMod.natCast_eq_zero_iff N l).mp e1.symm⟩
    · apply cast_inj_of_lt hc.1 hc'.1
      have : (a : ZMod l) * ((c : ZMod l) + u) = (a : ZMod l) * ((c' : ZMod l) + u) := by
        rw [e1, e2]
      exact add_right_cancel (mul_left_cancel₀ ha this)
  calc rho N a u l = (Cls N a u l).card := rfl
    _ ≤ (A0 ∪ A1).card := Finset.card_le_card hsub
    _ ≤ A0.card + A1.card := Finset.card_union_le _ _
    _ ≤ 2 := by omega

lemma rho_le_pred {N a u l : ℕ} (hA : Adm N a) (hN : Even N) (hl : l.Prime) :
    rho N a u l ≤ l - 1 := by
  by_cases h2 : l = 2
  · subst h2
    have ha2 : ¬ 2 ∣ a := by
      intro h
      have hmem : 2 ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hA.1⟩
      exact absurd (hA.2 2 hmem).1 (lt_irrefl 2)
    have haz : (a : ZMod 2) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact ha2
    have hNz : (N : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).mpr hN
    have hle : (Cls N a u 2).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro c hc c' hc'
      simp only [Cls, Finset.mem_filter, Finset.mem_range] at hc hc'
      have key : ∀ d, (((d + u : ℕ) : ZMod 2) = 0 ∨
          ((a * (d + u) : ℕ) : ZMod 2) = (N : ZMod 2)) → ((d : ZMod 2) + u = 0) := by
        intro d hd
        rcases hd with h | h
        · push_cast at h; exact h
        · rw [hNz] at h; push_cast at h
          rcases mul_eq_zero.mp h with h' | h'
          · exact absurd h' haz
          · exact h'
      apply cast_inj_of_lt hc.1 hc'.1
      have e1 := key c hc.2
      have e2 := key c' hc'.2
      have : (c : ZMod 2) + u = (c' : ZMod 2) + u := by rw [e1, e2]
      exact add_right_cancel this
    exact hle
  · have h3 : 3 ≤ l := by have := hl.two_le; omega
    have := rho_le_two (u := u) hA hl
    omega

lemma rho_ge_one {N a u l : ℕ} (hl : l.Prime) : 1 ≤ rho N a u l := by
  haveI := Fact.mk hl
  set c₀ : ℕ := (-(u : ZMod l)).val
  have hc₀ : c₀ ∈ Cls N a u l := by
    simp only [Cls, Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt _, Or.inl ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  exact Finset.card_pos.mpr ⟨c₀, hc₀⟩

lemma rho_ge_two {N a u l : ℕ} (hl : l.Prime) (hla : ¬ l ∣ a) (hlN : ¬ l ∣ N) :
    2 ≤ rho N a u l := by
  haveI := Fact.mk hl
  have haz : (a : ZMod l) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hla
  have hNz : (N : ZMod l) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hlN
  set c₀ : ℕ := (-(u : ZMod l)).val
  set c₁ : ℕ := ((N : ZMod l) / (a : ZMod l) - u).val
  have hc₀ : c₀ ∈ Cls N a u l := by
    simp only [Cls, Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt _, Or.inl ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have hc₁e : ((a * (c₁ + u) : ℕ) : ZMod l) = (N : ZMod l) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp
    ring
  have hc₁ : c₁ ∈ Cls N a u l := by
    simp only [Cls, Finset.mem_filter, Finset.mem_range]
    exact ⟨ZMod.val_lt _, Or.inr hc₁e⟩
  have hne : c₀ ≠ c₁ := by
    intro h
    have e0 : ((c₀ + u : ℕ) : ZMod l) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [h] at e0
    apply hNz
    rw [← hc₁e]
    push_cast at e0 ⊢
    rw [e0, mul_zero]
  have hsub : ({c₀, c₁} : Finset ℕ) ⊆ Cls N a u l := by
    intro c hc
    rcases Finset.mem_insert.mp hc with h | h
    · rw [h]; exact hc₀
    · rw [Finset.mem_singleton.mp h]; exact hc₁
  calc 2 = ({c₀, c₁} : Finset ℕ).card := (Finset.card_pair hne).symm
    _ ≤ rho N a u l := Finset.card_le_card hsub

/-- A good `q` gives a sifted `t = q - u`. -/
lemma not_mem_cls {N a u l t z : ℕ} (hl : l.Prime) (hlz : l ≤ z)
    (hq : (t + u).Prime) (hqz : z < t + u) (haq : a * (t + u) ≤ N)
    (hr : (N - a * (t + u)).Prime) (hrz : z < N - a * (t + u)) :
    t % l ∉ Cls N a u l := by
  intro hmem
  simp only [Cls, Finset.mem_filter] at hmem
  have hcast : ((t % l + u : ℕ) : ZMod l) = ((t + u : ℕ) : ZMod l) := by
    push_cast
    rw [ZMod.natCast_mod]
  rcases hmem.2 with h | h
  · rw [hcast, ZMod.natCast_eq_zero_iff] at h
    have := (Nat.prime_dvd_prime_iff_eq hl hq).mp h
    omega
  · have h' : ((a * (t + u) : ℕ) : ZMod l) = (N : ZMod l) := by
      rw [← h]; push_cast; rw [ZMod.natCast_mod]
    have hz : ((N - a * (t + u) : ℕ) : ZMod l) = 0 := by
      rw [Nat.cast_sub haq, h', sub_self]
    rw [ZMod.natCast_eq_zero_iff] at hz
    have := (Nat.prime_dvd_prime_iff_eq hl hr).mp hz
    omega

/-- The local factor `(p-1)/(p-2)` at the primes of `a N` above `2`. -/
noncomputable def Hfac (N a l : ℕ) : ℝ :=
  if l ∈ N.primeFactors ∪ a.primeFactors ∧ 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1

lemma Hfac_one_le (N a l : ℕ) : 1 ≤ Hfac N a l := by
  unfold Hfac
  split_ifs with h
  · have h2 : (2 : ℝ) < l := by exact_mod_cast h.2
    rw [le_div_iff₀ (by linarith)]; linarith
  · exact le_rfl

lemma local_le {N a u l : ℕ} (hA : Adm N a) (hN0 : N ≠ 0) (hl : l.Prime) :
    1 - (rho N a u l : ℝ) / l ≤ gTwo l * Hfac N a l := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have h1 := rho_ge_one (N := N) (a := a) (u := u) hl
  have h1' : (1 : ℝ) ≤ (rho N a u l : ℝ) := by exact_mod_cast h1
  by_cases h2 : l = 2
  · subst h2
    simp only [gTwo, Hfac, if_true, lt_irrefl, and_false, if_false, mul_one]
    norm_num
    linarith
  · have h3 : 3 ≤ l := by have := hl.two_le; omega
    have h3' : (3 : ℝ) ≤ l := by exact_mod_cast h3
    simp only [gTwo, h2, ite_false]
    by_cases hT : l ∈ N.primeFactors ∪ a.primeFactors
    · have hH : Hfac N a l = ((l : ℝ) - 1) / ((l : ℝ) - 2) := by
        simp only [Hfac, hT, true_and]
        rw [if_pos (by omega)]
      rw [hH]
      have e : (1 - 2 / (l : ℝ)) * (((l : ℝ) - 1) / ((l : ℝ) - 2)) = 1 - 1 / (l : ℝ) := by
        have hl2 : (l : ℝ) - 2 ≠ 0 := by linarith
        have hl0' : (l : ℝ) ≠ 0 := by linarith
        have ea : (1 : ℝ) - 2 / l = ((l : ℝ) - 2) / l := by field_simp
        have eb : (1 : ℝ) - 1 / l = ((l : ℝ) - 1) / l := by field_simp
        rw [ea, eb, div_mul_div_comm, mul_comm ((l : ℝ) - 2) ((l : ℝ) - 1),
          mul_div_mul_right _ _ hl2]
      rw [e]
      have : 1 / (l : ℝ) ≤ (rho N a u l : ℝ) / l := div_le_div_of_nonneg_right h1' hl0.le
      linarith
    · have hH : Hfac N a l = 1 := by simp only [Hfac, hT, false_and, ite_false]
      rw [hH, mul_one]
      have hla : ¬ l ∣ a := by
        intro h
        exact hT (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hl, h, hA.1⟩))
      have hlN : ¬ l ∣ N := by
        intro h
        exact hT (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hl, h, hN0⟩))
      have h2' : (2 : ℝ) ≤ (rho N a u l : ℝ) := by exact_mod_cast rho_ge_two (u := u) hl hla hlN
      have : 2 / (l : ℝ) ≤ (rho N a u l : ℝ) / l := div_le_div_of_nonneg_right h2' hl0.le
      linarith

lemma local_nonneg {N a u l : ℕ} (hA : Adm N a) (hN : Even N) (hl : l.Prime) :
    0 ≤ 1 - (rho N a u l : ℝ) / l := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have h := rho_le_pred (u := u) hA hN hl
  have h' : (rho N a u l : ℝ) ≤ l := by
    have : rho N a u l ≤ l := le_trans h (Nat.sub_le l 1)
    exact_mod_cast this
  rw [sub_nonneg, div_le_one hl0]
  exact h'

/-- The product of the local factors `H` over any set of primes is at most `S_a(N) / (2 C₂)`. -/
lemma prod_Hfac_le (N a : ℕ) (hA : Adm N a) (P : Finset ℕ) :
    ∏ l ∈ P, Hfac N a l ≤ KcThm114.Sa N a / (2 * KcThm114.twinConst) := by
  set T := N.primeFactors ∪ a.primeFactors
  have hPT : ∏ l ∈ P, Hfac N a l = ∏ l ∈ P ∩ T, Hfac N a l := by
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro x hx hnot
    have : x ∉ T := fun h => hnot (Finset.mem_inter.mpr ⟨hx, h⟩)
    simp only [Hfac]
    exact if_neg (fun h => this h.1)
  have hle : ∏ l ∈ P ∩ T, Hfac N a l ≤ ∏ l ∈ T, Hfac N a l := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_right : P ∩ T ⊆ T)]
    have h1 : 1 ≤ ∏ l ∈ T \ (P ∩ T), Hfac N a l :=
      Finset.one_le_prod₀ (fun l _ => Hfac_one_le N a l)
    have h0 : 0 ≤ ∏ l ∈ P ∩ T, Hfac N a l :=
      Finset.prod_nonneg (fun l _ => le_trans zero_le_one (Hfac_one_le N a l))
    nlinarith
  have hdisj : Disjoint N.primeFactors a.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpN hpa
    exact (hA.2 p hpa).2 (Nat.dvd_of_mem_primeFactors hpN)
  have hT : ∏ l ∈ T, Hfac N a l =
      (∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) *
        ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    rw [Finset.prod_union hdisj]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      simp only [Hfac, Finset.mem_union, hp, true_or, true_and]
    · apply Finset.prod_congr rfl
      intro p hp
      simp only [Hfac, Finset.mem_union, hp, or_true, true_and]
      rw [if_pos (hA.2 p hp).1]
  have hSa : KcThm114.Sa N a / (2 * KcThm114.twinConst) =
      (∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) *
        ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have htc := KcThm114.twinConst_pos
    have hS : KcThm114.Sing N = 2 * KcThm114.twinConst *
        ∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
      simp only [KcThm114.Sing, KcThm114.twinConst, KcThm114.twinFactor]
    rw [KcThm114.Sa, hS]
    field_simp
  rw [hPT, hSa, ← hT]
  exact hle

/-- The sieve density `V = ∏_{l ≤ z} (1 - ρ(l)/l)` is `≤ (∏ g) S_a(N) / (2 C₂)`. -/
lemma V_le (N a u : ℕ) (hA : Adm N a) (hN : Even N) (hN0 : N ≠ 0) (z : ℝ) :
    ∏ l ∈ primesUpTo z, (1 - (rho N a u l : ℝ) / l) ≤
      (∏ l ∈ primesUpTo z, gTwo l) * (KcThm114.Sa N a / (2 * KcThm114.twinConst)) := by
  have hprime : ∀ l ∈ primesUpTo z, l.Prime := fun l hl => (Finset.mem_filter.mp hl).2
  calc ∏ l ∈ primesUpTo z, (1 - (rho N a u l : ℝ) / l)
      ≤ ∏ l ∈ primesUpTo z, (gTwo l * Hfac N a l) :=
        Finset.prod_le_prod₀ (fun l hl => local_nonneg hA hN (hprime l hl))
          (fun l hl => local_le hA hN0 (hprime l hl))
    _ = (∏ l ∈ primesUpTo z, gTwo l) * ∏ l ∈ primesUpTo z, Hfac N a l :=
        Finset.prod_mul_distrib
    _ ≤ (∏ l ∈ primesUpTo z, gTwo l) * (KcThm114.Sa N a / (2 * KcThm114.twinConst)) := by
        apply mul_le_mul_of_nonneg_left (prod_Hfac_le N a hA _)
        exact Finset.prod_nonneg (fun l hl => gTwo_nonneg l (hprime l hl))

end KcSec10.SievePair
