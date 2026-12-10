import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B4b
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B4a
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B3
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Defs

namespace DLRR

open PluriRank Polynomial

noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- π 是 R 的一致化元 -/
def IsUnif (R : ValuationSubring K) (π : K) : Prop :=
  π ≠ 0 ∧ π ∈ R.nonunits ∧ ∀ z ∈ R.nonunits, π⁻¹ * z ∈ R

/-- R 是有理点：剩余域就是 k -/
def IsRat (R : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ R) ∧ R ≠ ⊤ ∧ ∀ z ∈ R, ∃ c : k, z - algebraMap k K c ∈ R.nonunits

/-- L(n·R)：只在 R 处有极点，阶数 ≤ n -/
def Lpt (R : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ R) (π : K) (n : ℕ) :
    Submodule k K := {
  carrier := {f | (∀ R' : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ R') → R' ≠ ⊤ → R' ≠ R →
    f ∈ R') ∧ π ^ n * f ∈ R}
  zero_mem' := by
    refine ⟨fun R' _ _ _ => R'.zero_mem, ?_⟩
    simp, add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨fun R' h1 h2 h3 => add_mem (ha1 R' h1 h2 h3) (hb1 R' h1 h2 h3), ?_⟩
    rw [mul_add]; exact add_mem ha2 hb2
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    refine ⟨fun R' h1 h2 h3 => ?_, ?_⟩
    · rw [Algebra.smul_def]; exact mul_mem (h1 c) (ha1 R' h1 h2 h3)
    · rw [Algebra.smul_def, mul_left_comm]; exact mul_mem (hk c) ha2 }

lemma mem_Lpt {R : ValuationSubring K} {hk : ∀ a : k, algebraMap k K a ∈ R} {π : K} {n : ℕ}
    {f : K} : f ∈ Lpt R hk π n ↔ (∀ R' : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ R') →
      R' ≠ ⊤ → R' ≠ R → f ∈ R') ∧ π ^ n * f ∈ R := Iff.rfl

namespace RRAux

open Classical in
/-- 权：R 处取 π^{-n}，别处取 1 -/
def wt (R : ValuationSubring K) (π : K) (n : ℕ) : ValuationSubring K → K :=
  fun R' => if R' = R then (π ^ n)⁻¹ else 1

lemma wt_self (R : ValuationSubring K) (π : K) (n : ℕ) : wt R π n R = (π ^ n)⁻¹ := by
  simp [wt]

lemma wt_ne {R R' : ValuationSubring K} (π : K) (n : ℕ) (h : R' ≠ R) : wt R π n R' = 1 := by
  simp [wt, h]

lemma wt_zero (R : ValuationSubring K) (π : K) : wt R π 0 = fun _ => 1 := by
  funext R'; simp [wt]

lemma wt_mono {R : ValuationSubring K} {π : K} (hπR : π ∈ R) (n : ℕ) (R' : ValuationSubring K)
    (x : K) (h : (wt R π n R')⁻¹ * x ∈ R') : (wt R π (n + 1) R')⁻¹ * x ∈ R' := by
  by_cases hR : R' = R
  · subst hR
    rw [wt_self] at h ⊢
    rw [inv_inv] at h ⊢
    rw [pow_succ, mul_comm (π ^ n) π, mul_assoc]
    exact mul_mem hπR h
  · rw [wt_ne π _ hR] at h ⊢
    exact h

lemma adm_wt (A : Type) [CommRing A] [Algebra A K] (R : ValuationSubring K) {π : K} (hπ : π ≠ 0)
    (n : ℕ) : Adm A (wt R π n) := by
  refine ⟨fun R' _ => ?_, (Set.finite_singleton R).subset ?_⟩
  · by_cases h : R' = R
    · subst h; rw [wt_self]; exact inv_ne_zero (pow_ne_zero _ hπ)
    · rw [wt_ne π n h]; exact one_ne_zero
  · rintro R' ⟨_, hn⟩
    by_contra h
    apply hn
    rw [wt_ne π n (show R' ≠ R from h), inv_one]
    exact ⟨R'.one_mem, R'.one_mem⟩

lemma exists_step {A S : Type} [CommRing A] [Algebra A K] [CommRing S] [IsDomain S] [Algebra A S]
    [Algebra S K] [IsScalarTower A S K] [IsIntegralClosure S A K] [IsFractionRing S K]
    [IsDedekindDomain S]
    (R : ValuationSubring K) (hRA : PlA A R) (π : K) (hπ : IsUnif R π) (n : ℕ) :
    ∃ x, InL A (wt R π (n + 1)) x ∧ ¬ InL A (wt R π n) x := by
  have hπ0 := hπ.1
  have hπR : π ∈ R := vs_nonunits_mem hπ.2.1
  obtain ⟨x, hx1, hx2⟩ := approx S {R} (by simpa using hRA) (fun _ => (π ^ (n + 1))⁻¹)
    (fun _ => (π ^ n)⁻¹) (by simp [hπ0])
  have key : π ^ n * x - π⁻¹ ∈ R := by
    have := hx1 R (Finset.mem_singleton_self R)
    simp only [inv_inv] at this
    have e : π ^ n * (x - (π ^ (n + 1))⁻¹) = π ^ n * x - π⁻¹ := by
      rw [mul_sub, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hπ0), one_mul]
    rwa [e] at this
  refine ⟨x, fun R' hR' => ?_, fun h => ?_⟩
  · by_cases hR : R' = R
    · subst hR
      rw [wt_self, inv_inv]
      have e : π ^ (n + 1) * x = π * (π ^ n * x - π⁻¹) + 1 := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hπ0, pow_succ]; ring
      rw [e]; exact add_mem (mul_mem hπR key) R'.one_mem
    · rw [wt_ne π _ hR, inv_one, one_mul]
      exact hx2 R' hR' (by simpa using hR)
  · have h1 := h R hRA
    rw [wt_self, inv_inv] at h1
    have hinv : π⁻¹ ∈ R := by
      have := sub_mem h1 key; simpa using this
    have := vs_mul_mem_nonunits hinv hπ.2.1
    rw [inv_mul_cancel₀ hπ0] at this
    exact vs_one_not_mem_nonunits R this

/-! ### RR2：空隙（一般部分） -/

lemma Lpt_mono {R : ValuationSubring K} {hk : ∀ a : k, algebraMap k K a ∈ R} {π : K}
    (hπR : π ∈ R) (n : ℕ) : Lpt R hk π n ≤ Lpt R hk π (n + 1) := by
  intro f hf
  rw [mem_Lpt] at hf ⊢
  refine ⟨hf.1, ?_⟩
  rw [pow_succ, mul_comm (π ^ n) π, mul_assoc]
  exact mul_mem hπR hf.2

/-- n 是极点阶：L(n) 中有恰好 n 阶极点的元素 -/
def NG (R : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ R) (π : K) (n : ℕ) : Prop :=
  ∃ f ∈ Lpt R hk π n, π ^ n * f ∉ R.nonunits

lemma le_of_not_NG {R : ValuationSubring K} {hk : ∀ a : k, algebraMap k K a ∈ R} {π : K}
    (hπ : IsUnif R π) (n : ℕ) (h : ¬ NG R hk π (n + 1)) :
    Lpt R hk π (n + 1) ≤ Lpt R hk π n := by
  intro f hf
  have hn : π ^ (n + 1) * f ∈ R.nonunits := by
    by_contra hc; exact h ⟨f, hf, hc⟩
  rw [mem_Lpt] at hf ⊢
  refine ⟨hf.1, ?_⟩
  have := hπ.2.2 _ hn
  rwa [pow_succ, mul_comm (π ^ n) π, mul_assoc, ← mul_assoc, inv_mul_cancel₀ hπ.1, one_mul]
    at this

lemma le_sup_of_NG {R : ValuationSubring K} (hR : IsRat (k := k) R) {π : K}
    (hπ : IsUnif R π) (n : ℕ) {h : K} (hh : h ∈ Lpt R hR.1 π (n + 1))
    (hu : π ^ (n + 1) * h ∉ R.nonunits) :
    Lpt R hR.1 π (n + 1) ≤ Lpt R hR.1 π n ⊔ Submodule.span k {h} := by
  intro f hf
  set u := π ^ (n + 1) * h with hu_def
  have hu0 : u ≠ 0 := by
    intro h0; apply hu; rw [h0]; exact (R.nonunits).zero_mem
  have huinv : u⁻¹ ∈ R := vs_unit_of_not_nonunits hu0 hu
  obtain ⟨c, hc⟩ := hR.2.2 (π ^ (n + 1) * f * u⁻¹) (mul_mem ((mem_Lpt.1 hf).2) huinv)
  have hmem : f - c • h ∈ Lpt R hR.1 π (n + 1) :=
    sub_mem hf (Submodule.smul_mem _ c hh)
  have key : π ^ (n + 1) * (f - c • h) ∈ R.nonunits := by
    have e : π ^ (n + 1) * (f - c • h) = u * (π ^ (n + 1) * f * u⁻¹ - algebraMap k K c) := by
      rw [mul_sub u, show u * (π ^ (n + 1) * f * u⁻¹) = π ^ (n + 1) * f by
        rw [mul_comm, mul_assoc, inv_mul_cancel₀ hu0, mul_one], Algebra.smul_def, hu_def]
      ring
    rw [e]
    exact vs_mul_mem_nonunits ((mem_Lpt.1 hh).2) hc
  have hfn : f - c • h ∈ Lpt R hR.1 π n := by
    rw [mem_Lpt] at hmem ⊢
    refine ⟨hmem.1, ?_⟩
    have := hπ.2.2 _ key
    rwa [pow_succ, mul_comm (π ^ n) π, mul_assoc, ← mul_assoc, inv_mul_cancel₀ hπ.1, one_mul]
      at this
  have : f = (f - c • h) + c • h := by abel
  rw [this]
  exact add_mem (Submodule.mem_sup_left hfn)
    (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self h)))

lemma NG_add {R : ValuationSubring K} {hk : ∀ a : k, algebraMap k K a ∈ R} {π : K}
    {a b : ℕ} (ha : NG R hk π a) (hb : NG R hk π b) : NG R hk π (a + b) := by
  obtain ⟨f, hf, hf'⟩ := ha
  obtain ⟨h, hh, hh'⟩ := hb
  rw [mem_Lpt] at hf hh
  refine ⟨f * h, ⟨fun R' h1 h2 h3 => mul_mem (hf.1 R' h1 h2 h3) (hh.1 R' h1 h2 h3), ?_⟩, ?_⟩
  · have e : π ^ (a + b) * (f * h) = (π ^ a * f) * (π ^ b * h) := by ring
    rw [e]; exact mul_mem hf.2 hh.2
  · have e : π ^ (a + b) * (f * h) = (π ^ a * f) * (π ^ b * h) := by ring
    rw [e]; exact vs_mul_not_nonunits hf.2 hh.2 hf' hh'

lemma not_mem_pred_of_NG {R : ValuationSubring K} {hk : ∀ a : k, algebraMap k K a ∈ R} {π : K}
    (hπ : IsUnif R π) {n : ℕ} (hn : 1 ≤ n) (h : NG R hk π n) :
    ∃ f ∈ Lpt R hk π n, f ∉ Lpt R hk π (n - 1) := by
  obtain ⟨f, hf, hf'⟩ := h
  refine ⟨f, hf, fun hc => hf' ?_⟩
  rw [mem_Lpt] at hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hc
  rw [pow_succ, mul_comm (π ^ m) π, mul_assoc]
  exact vs_mul_mem_nonunits hc.2 hπ.2.1 |> fun h => by rwa [mul_comm] at h




/-! ### RR3 的一般引理 -/

lemma one_mem_Lpt {R : ValuationSubring K} {hk : ∀ a : k, algebraMap k K a ∈ R} {π : K} :
    (1 : K) ∈ Lpt R hk π 0 :=
  mem_Lpt.2 ⟨fun R' _ _ _ => R'.one_mem, by simpa using R.one_mem⟩

lemma mul_mem_Lpt {R : ValuationSubring K} {hk : ∀ a : k, algebraMap k K a ∈ R} {π : K}
    {a b : ℕ} {f h : K} (hf : f ∈ Lpt R hk π a) (hh : h ∈ Lpt R hk π b) :
    f * h ∈ Lpt R hk π (a + b) := by
  rw [mem_Lpt] at hf hh ⊢
  refine ⟨fun R' h1 h2 h3 => mul_mem (hf.1 R' h1 h2 h3) (hh.1 R' h1 h2 h3), ?_⟩
  have e : π ^ (a + b) * (f * h) = (π ^ a * f) * (π ^ b * h) := by ring
  rw [e]; exact mul_mem hf.2 hh.2

lemma Lpt_mono' {R : ValuationSubring K} {hk : ∀ a : k, algebraMap k K a ∈ R} {π : K}
    (hπR : π ∈ R) {a b : ℕ} (hab : a ≤ b) : Lpt R hk π a ≤ Lpt R hk π b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (Lpt_mono hπR b)

lemma pow_mem_Lpt {R : ValuationSubring K} {hk : ∀ a : k, algebraMap k K a ∈ R} {π : K}
    {u : K} (hu : u ∈ Lpt R hk π 1) (i : ℕ) : u ^ i ∈ Lpt R hk π i := by
  induction i with
  | zero => simpa using one_mem_Lpt
  | succ i ih => rw [pow_succ]; exact mul_mem_Lpt ih hu

lemma aeval_mem_Lpt {R : ValuationSubring K} {hk : ∀ a : k, algebraMap k K a ∈ R} {π : K}
    (hπR : π ∈ R) {u : K} (hu : u ∈ Lpt R hk π 1) {m : ℕ} {P : k[X]}
    (hP : P ∈ Polynomial.degreeLT k (m + 1)) : Polynomial.aeval u P ∈ Lpt R hk π m := by
  have hnd : P.natDegree < m + 1 := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hP0).2 (Polynomial.mem_degreeLT.1 hP)
  rw [Polynomial.aeval_eq_sum_range' hnd]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  have : i ≤ m := by rw [Finset.mem_range] at hi; omega
  exact Lpt_mono' hπR this (pow_mem_Lpt hu i)

variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]

lemma mem_LL (a : ValuationSubring K → K) (f : K) :
    f ∈ Lfin k K a ⊓ Linf k K a ↔ ∀ R', IsPlace k K R' → (a R')⁻¹ * f ∈ R' := by
  simp only [Submodule.mem_inf, Lfin, Linf, Submodule.mem_iInf]
  constructor
  · rintro ⟨h1, h2⟩ R' hP
    by_cases ht : tt k K ∈ R'
    · exact h1 R' hP ht
    · exact h2 R' hP ht
  · intro h
    exact ⟨fun R' hP _ => h R' hP, fun R' hP _ => h R' hP⟩

lemma Lpt_eq (R : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ R) (hR : R ≠ ⊤) (π : K)
    (n : ℕ) : Lpt R hk π n = Lfin k K (wt R π n) ⊓ Linf k K (wt R π n) := by
  ext f
  rw [mem_LL, mem_Lpt]
  constructor
  · rintro ⟨h1, h2⟩ R' hP
    by_cases h : R' = R
    · subst h; rw [wt_self, inv_inv]; exact h2
    · rw [wt_ne π n h, inv_one, one_mul]; exact h1 R' hP.1 hP.2 h
  · intro h
    refine ⟨fun R' h1 h2 h3 => ?_, ?_⟩
    · have := h R' ⟨h1, h2⟩
      rwa [wt_ne π n h3, inv_one, one_mul] at this
    · have := h R ⟨hk, hR⟩
      rwa [wt_self, inv_inv] at this

lemma Lfin_wt_zero (R : ValuationSubring K) (π : K) : Lfin k K (wt R π 0) = Mm k K 0 := by
  rw [Mm_eq, wt_zero]; congr 1; funext R'; simp

lemma Linf_wt_zero (R : ValuationSubring K) (π : K) : Linf k K (wt R π 0) = Nm k K 0 := by
  rw [Nm_eq, wt_zero]; congr 1; funext R'; simp

theorem chi_zero_eq (hS : FFSetting k K) :
    chi k K (Mm k K 0) (Nm k K 0) = 1 - (Module.finrank k (ffPluri k K 1) : ℤ) := by
  haveI := hS.charZero
  haveI := hS.fin
  haveI : CharZero (RatFunc k) := RatFunc.instCharZero
  haveI : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  have hB : (Algebra.traceForm (RatFunc k) K).Nondegenerate := traceForm_nondegenerate _ _
  obtain ⟨hM, hN, _⟩ := FFlat hS 0
  obtain ⟨_, h⟩ := FFc_duality (Algebra.traceForm (RatFunc k) K) hB _ _ hM hN
  obtain ⟨d1, d2⟩ := FFd hS 0
  rw [d1, d2, sub_zero] at h
  have hg := FFa hS 1 one_pos
  rw [Nat.cast_one] at hg
  unfold chi
  rw [h, FFconst hS, hg]
  push_cast; ring

theorem chi_wt (hS : FFSetting k K) (R : ValuationSubring K) (hR : IsPlace k K R) (π : K)
    (hπ : IsUnif R π) (n : ℕ) :
    chi k K (Lfin k K (wt R π 0)) (Linf k K (wt R π 0)) + n ≤
      chi k K (Lfin k K (wt R π n)) (Linf k K (wt R π n)) := by
  haveI := hS.fin
  haveI := hS.charZero
  haveI : CharZero (RatFunc k) := RatFunc.instCharZero
  haveI : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  have hπR : π ∈ R := vs_nonunits_mem hπ.2.1
  have hAf := fun m => adm_wt k[X] R hπ.1 m
  have hAi := fun m => adm_wt (Oinf k) R hπ.1 m
  induction n with
  | zero => simp
  | succ n ih =>
    suffices h : chi k K (Lfin k K (wt R π n)) (Linf k K (wt R π n)) + 1 ≤
        chi k K (Lfin k K (wt R π (n + 1))) (Linf k K (wt R π (n + 1))) by
      push_cast; linarith
    have hMM : Lfin k K (wt R π n) ≤ Lfin k K (wt R π (n + 1)) := by
      intro x hx
      simp only [Lfin, Submodule.mem_iInf] at hx ⊢
      intro R' hP ht
      exact wt_mono hπR n R' x (hx R' hP ht)
    have hNN : Linf k K (wt R π n) ≤ Linf k K (wt R π (n + 1)) := by
      intro x hx
      simp only [Linf, Submodule.mem_iInf] at hx ⊢
      intro R' hP ht
      exact wt_mono hπR n R' x (hx R' hP ht)
    by_cases ht : tt k K ∈ R
    · have hN : Linf k K (wt R π (n + 1)) = Linf k K (wt R π n) := by
        ext x
        simp only [Linf, Submodule.mem_iInf]
        refine forall_congr' fun R' => forall_congr' fun hP => forall_congr' fun ht' => ?_
        have hne : R' ≠ R := fun h => ht' (h ▸ ht)
        show (wt R π (n + 1) R')⁻¹ * x ∈ R' ↔ (wt R π n R')⁻¹ * x ∈ R'
        rw [wt_ne π _ hne, wt_ne π _ hne]
      rw [hN]
      have h0 : Module.Finite k ↥(Lfin k K (wt R π (n + 1)) ⊓ Linf k K (wt R π n)) :=
        Lfin_Linf_finite (hAf _) (hAi _)
      have h1 : Module.Finite k (K ⧸ (Lfin k K (wt R π n) ⊔ Linf k K (wt R π n))) :=
        h1_fin (Lfin_lattice (hAf _)) (Linf_lattice (hAi _))
      have hst := step_aux _ _ _ hMM h0 h1
      rw [chi_stepM hMM h0 h1]
      haveI := hst.1
      obtain ⟨x, hx1, hx2⟩ := exists_step (S := integralClosure k[X] K) R
        ((plA_poly_iff R).2 ⟨hR, ht⟩) π hπ n
      have hx1' : x ∈ Lfin k K (wt R π (n + 1)) := by rw [Lfin_eq]; exact hx1
      have hx2' : x ∉ Lfin k K (wt R π n) := by rw [Lfin_eq]; exact hx2
      haveI : Nontrivial (↥(Lfin k K (wt R π (n + 1))) ⧸
          (Lfin k K (wt R π n)).comap (Lfin k K (wt R π (n + 1))).subtype) :=
        ⟨⟨Submodule.Quotient.mk ⟨x, hx1'⟩, 0, by
          rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; exact hx2'⟩⟩
      have := Module.finrank_pos (R := k) (M := ↥(Lfin k K (wt R π (n + 1))) ⧸
          (Lfin k K (wt R π n)).comap (Lfin k K (wt R π (n + 1))).subtype)
      omega
    · have hM : Lfin k K (wt R π (n + 1)) = Lfin k K (wt R π n) := by
        ext x
        simp only [Lfin, Submodule.mem_iInf]
        refine forall_congr' fun R' => forall_congr' fun hP => forall_congr' fun ht' => ?_
        have hne : R' ≠ R := fun h => ht (h ▸ ht')
        show (wt R π (n + 1) R')⁻¹ * x ∈ R' ↔ (wt R π n R')⁻¹ * x ∈ R'
        rw [wt_ne π _ hne, wt_ne π _ hne]
      rw [hM]
      have h0 : Module.Finite k ↥(Lfin k K (wt R π n) ⊓ Linf k K (wt R π (n + 1))) :=
        Lfin_Linf_finite (hAf _) (hAi _)
      have h1 : Module.Finite k (K ⧸ (Lfin k K (wt R π n) ⊔ Linf k K (wt R π n))) :=
        h1_fin (Lfin_lattice (hAf _)) (Linf_lattice (hAi _))
      rw [chi_stepN hNN h0 h1]
      have hst := step_aux (Linf k K (wt R π n)) (Linf k K (wt R π (n + 1)))
        (Lfin k K (wt R π n)) hNN (by rw [inf_comm]; exact h0) (by rw [sup_comm]; exact h1)
      haveI := hst.1
      obtain ⟨x, hx1, hx2⟩ := exists_step (S := integralClosure (Oinf k) K) R
        ((plA_Oinf_iff R).2 ⟨hR, ht⟩) π hπ n
      have hx1' : x ∈ Linf k K (wt R π (n + 1)) := by rw [Linf_eq]; exact hx1
      have hx2' : x ∉ Linf k K (wt R π n) := by rw [Linf_eq]; exact hx2
      haveI : Nontrivial (↥(Linf k K (wt R π (n + 1))) ⧸
          (Linf k K (wt R π n)).comap (Linf k K (wt R π (n + 1))).subtype) :=
        ⟨⟨Submodule.Quotient.mk ⟨x, hx1'⟩, 0, by
          rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; exact hx2'⟩⟩
      have := Module.finrank_pos (R := k) (M := ↥(Linf k K (wt R π (n + 1))) ⧸
          (Linf k K (wt R π n)).comap (Linf k K (wt R π (n + 1))).subtype)
      omega

theorem riemann_aux (hS : FFSetting k K) (R : ValuationSubring K) (hR : IsRat (k := k) R)
    (π : K) (hπ : IsUnif R π) (n : ℕ) :
    n + 1 ≤ Module.finrank k ↥(Lpt R hR.1 π n) + Module.finrank k ↥(ffPluri k K 1) := by
  have h := chi_wt hS R ⟨hR.1, hR.2.1⟩ π hπ n
  rw [Lfin_wt_zero, Linf_wt_zero, chi_zero_eq hS] at h
  rw [Lpt_eq R hR.1 hR.2.1 π n]
  unfold chi at h
  have : (0 : ℤ) ≤ Module.finrank k (K ⧸ (Lfin k K (wt R π n) ⊔ Linf k K (wt R π n))) :=
    Int.natCast_nonneg _
  omega


lemma Lpt_finite (hS : FFSetting k K) (R : ValuationSubring K) (hR : IsPlace k K R) {π : K}
    (hπ : π ≠ 0) (n : ℕ) : Module.Finite k ↥(Lpt R hR.1 π n) := by
  haveI := hS.fin
  haveI := hS.charZero
  haveI : CharZero (RatFunc k) := RatFunc.instCharZero
  haveI : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  rw [Lpt_eq R hR.1 hR.2 π n]
  exact Lfin_Linf_finite (adm_wt k[X] R hπ n) (adm_wt (Oinf k) R hπ n)

lemma Lpt_zero (hS : FFSetting k K) (R : ValuationSubring K) (hR : IsPlace k K R) (π : K) :
    Module.finrank k ↥(Lpt R hR.1 π 0) = 1 := by
  rw [Lpt_eq R hR.1 hR.2 π 0, Lfin_wt_zero, Linf_wt_zero]
  exact FFconst hS

open Classical in
lemma ell_succ (hS : FFSetting k K) (R : ValuationSubring K) (hR : IsRat (k := k) R) {π : K}
    (hπ : IsUnif R π) (n : ℕ) :
    Module.finrank k ↥(Lpt R hR.1 π (n + 1)) ≤ Module.finrank k ↥(Lpt R hR.1 π n) +
      (if NG R hR.1 π (n + 1) then 1 else 0) := by
  have hP : IsPlace k K R := ⟨hR.1, hR.2.1⟩
  haveI := Lpt_finite hS R hP hπ.1 n
  haveI := Lpt_finite hS R hP hπ.1 (n + 1)
  split_ifs with h
  · obtain ⟨g, hg, hg'⟩ := h
    have hle := le_sup_of_NG hR hπ n hg hg'
    haveI : FiniteDimensional k ↥(Submodule.span k {g}) := inferInstance
    have a1 := Submodule.finrank_mono hle
    have a2 := Submodule.finrank_add_le_finrank_add_finrank (Lpt R hR.1 π n) (Submodule.span k {g})
    have a3 : Module.finrank k ↥(Submodule.span k {g}) ≤ 1 := by
      have := finrank_span_le_card (R := k) ({g} : Set K)
      simpa using this
    omega
  · have := Submodule.finrank_mono (le_of_not_NG hπ n h)
    omega

open Classical in
lemma ell_le (hS : FFSetting k K) (R : ValuationSubring K) (hR : IsRat (k := k) R) {π : K}
    (hπ : IsUnif R π) (n : ℕ) :
    Module.finrank k ↥(Lpt R hR.1 π n) ≤
      1 + ((Finset.range n).filter (fun i => NG R hR.1 π (i + 1))).card := by
  induction n with
  | zero => rw [Lpt_zero hS R ⟨hR.1, hR.2.1⟩]; simp
  | succ n ih =>
    have := ell_succ hS R hR hπ n
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs at this ⊢ with h
    · rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · omega

theorem nongap_aux (hS : FFSetting k K) (R : ValuationSubring K) (hR : IsRat (k := k) R)
    (π : K) (hπ : IsUnif R π) (n : ℕ) (hn : 2 * Module.finrank k ↥(ffPluri k K 1) ≤ n)
    (hn1 : 1 ≤ n) : NG R hR.1 π n := by
  classical
  by_contra hγ
  set g := Module.finrank k ↥(ffPluri k K 1)
  have hRR := riemann_aux hS R hR π hπ n
  have hl := ell_le hS R hR hπ n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.range_add_one, Finset.filter_insert, if_neg hγ] at hl
  set A := (Finset.range m).filter (fun i => NG R hR.1 π (i + 1))
  set B := (Finset.range m).filter (fun i => ¬ NG R hR.1 π (i + 1))
  have hAB : A.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun i => m - 1 - i) ?_ ?_
    · intro i hi
      simp only [A, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi
      simp only [B, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨by omega, fun hc => hγ ?_⟩
      have := NG_add hi.2 hc
      rwa [show i + 1 + (m - 1 - i + 1) = m + 1 by omega] at this
    · intro i hi j hj hij
      simp only [A, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
      simp only at hij
      omega
  have hsum : A.card + B.card = m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  omega


theorem adjoin_top_aux (hS : FFSetting k K) (R : ValuationSubring K) (hR : IsRat (k := k) R)
    (π : K) (hπ : IsUnif R π) (u : K) (hu1 : u ∈ Lpt R hR.1 π 1)
    (hu' : π ^ 1 * u ∉ R.nonunits) : IntermediateField.adjoin k {u} = ⊤ := by
  classical
  haveI := hS.fin
  haveI := hS.charZero
  haveI : CharZero (RatFunc k) := RatFunc.instCharZero
  haveI : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  have hP : IsPlace k K R := ⟨hR.1, hR.2.1⟩
  have hπR : π ∈ R := vs_nonunits_mem hπ.2.1
  have hu1' := mem_Lpt.1 hu1
  have huR : u ∉ R := by
    intro h; apply hu'; rw [pow_one, mul_comm]; exact vs_mul_mem_nonunits h hπ.2.1
  have htu : Transcendental k u := by
    intro halg
    obtain ⟨c, hc⟩ := hS.const u halg.isIntegral
    exact huR (hc ▸ hR.1 c)
  have htt : Transcendental k (tt k K) := by
    intro halg
    obtain ⟨c, hc⟩ := hS.const _ halg.isIntegral
    apply hS.dt_ne
    rw [← hc]
    exact (KaehlerDifferential.D k K).map_algebraMap c
  -- K is algebraic over k[t]
  set xt : Unit → K := fun _ => tt k K with hxt_def
  have hxt : AlgebraicIndependent k xt := algebraicIndependent_unique_type_iff.2 htt
  have halgt : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range xt)) K := by
    constructor
    intro z
    have hz : IsAlgebraic (RatFunc k) z := IsAlgebraic.of_finite (RatFunc k) z
    have hz' : IsAlgebraic k[X] z := (IsFractionRing.isAlgebraic_iff k[X] (RatFunc k) K).2 hz
    let T := Algebra.adjoin k (Set.range xt)
    let φ : k[X] →+* T :=
      (Polynomial.aeval (⟨tt k K, Algebra.subset_adjoin ⟨(), rfl⟩⟩ : T)).toRingHom
    have hφ : (algebraMap T K).comp φ = algebraMap k[X] K := by
      refine RingHom.ext fun p => ?_
      show ((Polynomial.aeval (⟨tt k K, Algebra.subset_adjoin ⟨(), rfl⟩⟩ : T) p : T) : K) = _
      rw [Polynomial.aeval_subalgebra_coe, algebraMap_poly_K]
    have hinj : Function.Injective φ := by
      intro p q h
      apply algebraMap_poly_K_injective (k := k) (K := K)
      have := congrArg (algebraMap T K) h
      rw [← RingHom.comp_apply, ← RingHom.comp_apply, hφ] at this
      exact this
    obtain ⟨p, hp0, hpz⟩ := hz'
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hinj).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ, ← Polynomial.aeval_def]
    exact hpz
  have hbt : IsTranscendenceBasis k xt := hxt.isTranscendenceBasis_iff_isAlgebraic.2 halgt
  set xu : Unit → K := fun _ => u with hxu_def
  have hxu : AlgebraicIndependent k xu := algebraicIndependent_unique_type_iff.2 htu
  have hbu : IsTranscendenceBasis k xu :=
    hxu.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← hbt.cardinalMk_eq_trdeg])
  have halgu := hbu.isAlgebraic
  have hrange : Set.range xu = {u} := Set.range_const
  -- counting
  by_contra hne
  obtain ⟨w, hw⟩ : ∃ w, w ∉ IntermediateField.adjoin k {u} := by
    by_contra h
    push_neg at h
    exact hne (eq_top_iff.2 fun w _ => h w)
  have hmemk : ∀ p : k[X], Polynomial.aeval u p ∈ IntermediateField.adjoin k {u} := fun p =>
    IntermediateField.algebra_adjoin_le_adjoin k {u} (Polynomial.aeval_mem_adjoin_singleton k u)
  have hTle : ∀ a ∈ Algebra.adjoin k (Set.range xu), a ∈ IntermediateField.adjoin k {u} := by
    intro a ha
    rw [hrange] at ha
    exact IntermediateField.algebra_adjoin_le_adjoin k {u} ha
  obtain ⟨y, hy0, hyint⟩ := (halgu.isAlgebraic w).exists_integral_multiple
  set w' : K := (y : K) * w with hw'_def
  have hint : IsIntegral (Algebra.adjoin k (Set.range xu)) w' := hyint
  have hy0K : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hw' : w' ∉ IntermediateField.adjoin k {u} := by
    intro h
    apply hw
    have e : w = (y : K)⁻¹ * w' := by rw [hw'_def, ← mul_assoc, inv_mul_cancel₀ hy0K, one_mul]
    rw [e]
    exact mul_mem (inv_mem (hTle _ y.2)) h
  have hw0 : w' ≠ 0 := fun h => hw' (h ▸ zero_mem _)
  have hTR' : ∀ R' : ValuationSubring K, IsPlace k K R' → R' ≠ R →
      ∀ a : Algebra.adjoin k (Set.range xu), algebraMap (Algebra.adjoin k (Set.range xu)) K a ∈ R' := by
    intro R' hP' hne' a
    show (a : K) ∈ R'
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => hP'.1 c)
      (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem hx hy) a.2
    obtain ⟨_, rfl⟩ := hx
    exact hu1'.1 R' hP'.1 hP'.2 hne'
  have hw'R' : ∀ R' : ValuationSubring K, IsPlace k K R' → R' ≠ R → w' ∈ R' :=
    fun R' hP' hne' => mem_of_isIntegral_of_le (hTR' R' hP' hne') w' hint
  obtain ⟨c, hc⟩ : ∃ c : ℕ, π ^ c * w' ∈ R := by
    by_cases ht : tt k K ∈ R
    · obtain ⟨c, hc⟩ := exists_pow_div_mem (integralClosure k[X] K)
        ((plA_poly_iff R).2 ⟨hP, ht⟩) hπ.2.1 (inv_ne_zero hw0)
      rw [inv_inv, mul_comm] at hc
      exact ⟨c, hc⟩
    · obtain ⟨c, hc⟩ := exists_pow_div_mem (integralClosure (Oinf k) K)
        ((plA_Oinf_iff R).2 ⟨hP, ht⟩) hπ.2.1 (inv_ne_zero hw0)
      rw [inv_inv, mul_comm] at hc
      exact ⟨c, hc⟩
  have hwL : w' ∈ Lpt R hR.1 π c :=
    mem_Lpt.2 ⟨fun R' h1 h2 h3 => hw'R' R' ⟨h1, h2⟩ h3, hc⟩
  let D := Polynomial.degreeLT k (c + 1)
  let Φ : (D × D) →ₗ[k] K :=
    (Polynomial.aeval u).toLinearMap ∘ₗ D.subtype ∘ₗ LinearMap.fst k D D +
      (LinearMap.mulRight k w') ∘ₗ (Polynomial.aeval u).toLinearMap ∘ₗ D.subtype ∘ₗ
        LinearMap.snd k D D
  have hΦ : ∀ z : D × D, Φ z = Polynomial.aeval u (z.1 : k[X]) +
      Polynomial.aeval u (z.2 : k[X]) * w' := fun z => rfl
  have hΦL : ∀ z, Φ z ∈ Lpt R hR.1 π (2 * c) := by
    rintro ⟨P, Q⟩
    rw [hΦ]
    refine add_mem (Lpt_mono' hπR (by omega) (aeval_mem_Lpt hπR hu1 P.2)) ?_
    have := mul_mem_Lpt (aeval_mem_Lpt hπR hu1 Q.2) hwL
    rwa [show c + c = 2 * c by ring] at this
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨P, Q⟩ h
    rw [hΦ] at h
    have hQ : Polynomial.aeval u (Q : k[X]) = 0 := by
      by_contra hQ
      apply hw'
      have e : w' = -(Polynomial.aeval u (P : k[X])) / Polynomial.aeval u (Q : k[X]) := by
        field_simp
        linear_combination h
      rw [e]
      exact div_mem (neg_mem (hmemk _)) (hmemk _)
    have hP' : Polynomial.aeval u (P : k[X]) = 0 := by
      rw [hQ, zero_mul, add_zero] at h; exact h
    have hP0 : (P : k[X]) = 0 := by
      by_contra hne'; exact htu ⟨_, hne', hP'⟩
    have hQ0 : (Q : k[X]) = 0 := by
      by_contra hne'; exact htu ⟨_, hne', hQ⟩
    exact Prod.ext (Subtype.ext hP0) (Subtype.ext hQ0)
  haveI := Lpt_finite hS R hP hπ.1 (2 * c)
  haveI : FiniteDimensional k D := LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv k (c + 1)).symm
  have hdim := LinearMap.finrank_le_finrank_of_injective
    (f := Φ.codRestrict (Lpt R hR.1 π (2 * c)) hΦL)
    (fun a b hab => hinj (congrArg Subtype.val hab))
  have hD : Module.finrank k D = c + 1 := by
    rw [(Polynomial.degreeLTEquiv k (c + 1)).finrank_eq, Module.finrank_fin_fun]
  rw [Module.finrank_prod, hD] at hdim
  have hl := ell_le hS R hR hπ (2 * c)
  have hcard := Finset.card_filter_le (Finset.range (2 * c)) (fun i => NG R hR.1 π (i + 1))
  rw [Finset.card_range] at hcard
  omega

theorem h1_zero_eq (hS : FFSetting k K) :
    Module.finrank k (K ⧸ (Mm k K 0 ⊔ Nm k K 0)) = Module.finrank k ↥(ffPluri k K 1) := by
  haveI := hS.charZero
  haveI := hS.fin
  haveI : CharZero (RatFunc k) := RatFunc.instCharZero
  haveI : Algebra.IsSeparable (RatFunc k) K := Algebra.IsSeparable.of_integral _ _
  have hB : (Algebra.traceForm (RatFunc k) K).Nondegenerate := traceForm_nondegenerate _ _
  obtain ⟨hM, hN, _⟩ := FFlat hS 0
  obtain ⟨_, h⟩ := FFc_duality (Algebra.traceForm (RatFunc k) K) hB _ _ hM hN
  obtain ⟨d1, d2⟩ := FFd hS 0
  rw [d1, d2, sub_zero] at h
  have hg := FFa hS 1 one_pos
  rw [Nat.cast_one] at hg
  rw [h, hg]

theorem g_zero_of_surj (hS : FFSetting k K)
    (hsurj : ∀ z : K, ∃ c : RatFunc k, algebraMap (RatFunc k) K c = z) :
    Module.finrank k ↥(ffPluri k K 1) = 0 := by
  haveI := hS.fin
  rw [← h1_zero_eq hS]
  have htop : Mm k K 0 ⊔ Nm k K 0 = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨c, rfl⟩ := hsurj z
    obtain ⟨q, hq⟩ := FFcAux.exists_poly_sub c
    have hO : c - algebraMap k[X] (RatFunc k) q ∈ Oinf k :=
      (FFcAux.mem_Oinf_iff _).2 (FFcAux.Sb_mono (by norm_num) hq)
    have e : algebraMap (RatFunc k) K c = algebraMap k[X] K q +
        algebraMap (Oinf k) K ⟨_, hO⟩ := by
      rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) K q]
      show _ = _ + algebraMap (RatFunc k) K (c - algebraMap k[X] (RatFunc k) q)
      rw [map_sub]; ring
    rw [e]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [Mm_mem_iff]
      intro R' hP ht
      simp only [zpow_zero, inv_one, one_mul]
      rw [algebraMap_poly_K]
      exact aeval_mem_of hP.1 ht q
    · rw [Nm_mem_iff]
      intro R' hP ht
      simp only [zpow_zero, inv_one, one_mul]
      exact ((plA_Oinf_iff R').2 ⟨hP, ht⟩).2 _
  rw [htop]
  exact Module.finrank_zero_of_subsingleton


theorem genus_zero_aux (hS : FFSetting k K) (R : ValuationSubring K) (hR : IsRat (k := k) R)
    (h0 : Module.finrank k ↥(ffPluri k K 1) = 0) :
    ∃ u : K, IntermediateField.adjoin k {u} = ⊤ ∧ u ∉ R ∧
      ∀ R' : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ R') → R' ≠ ⊤ → R' ≠ R → u ∈ R' := by
  have hP : IsPlace k K R := ⟨hR.1, hR.2.1⟩
  obtain ⟨π, hπ⟩ : ∃ π, IsUnif R π := exists_unif (FFP_dvr hS R hP)
  obtain ⟨u, hu1, hu'⟩ := nongap_aux hS R hR π hπ 1 (by omega) le_rfl
  have huR : u ∉ R := by
    intro h; apply hu'; rw [pow_one, mul_comm]; exact vs_mul_mem_nonunits h hπ.2.1
  exact ⟨u, adjoin_top_aux hS R hR π hπ u hu1 hu', huR, (mem_Lpt.1 hu1).1⟩

end RRAux

variable [CharZero k]

theorem riemann_point (hK : FFHyp k K) (R : ValuationSubring K) (hR : IsRat (k := k) R)
    (π : K) (hπ : IsUnif R π) (n : ℕ) :
    n + 1 ≤ Module.finrank k ↥(Lpt R hR.1 π n) + Module.finrank k ↥(ffPluri k K 1) := by
  obtain ⟨_, _, hS⟩ := FF0 (k := k) (K := K) hK
  exact RRAux.riemann_aux hS R hR π hπ n

theorem nongap (hK : FFHyp k K) (R : ValuationSubring K) (hR : IsRat (k := k) R)
    (π : K) (hπ : IsUnif R π) (n : ℕ) (hn : 2 * Module.finrank k ↥(ffPluri k K 1) ≤ n)
    (hn1 : 1 ≤ n) :
    ∃ f ∈ Lpt R hR.1 π n, f ∉ Lpt R hR.1 π (n - 1) := by
  obtain ⟨_, _, hS⟩ := FF0 (k := k) (K := K) hK
  exact RRAux.not_mem_pred_of_NG hπ hn1 (RRAux.nongap_aux hS R hR π hπ n hn hn1)

theorem genus_zero_coord (hK : FFHyp k K) (R : ValuationSubring K) (hR : IsRat (k := k) R)
    (h0 : Module.finrank k ↥(ffPluri k K 1) = 0) :
    ∃ u : K, IntermediateField.adjoin k {u} = ⊤ ∧ u ∉ R ∧
      ∀ R' : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ R') → R' ≠ ⊤ → R' ≠ R → u ∈ R' := by
  obtain ⟨_, _, hS⟩ := FF0 (k := k) (K := K) hK
  exact RRAux.genus_zero_aux hS R hR h0

theorem adjoin_top_of_NG1 (hK : FFHyp k K) (R : ValuationSubring K) (hR : IsRat (k := k) R)
    (π : K) (hπ : IsUnif R π) (u : K) (hu1 : u ∈ Lpt R hR.1 π 1)
    (hu' : π ^ 1 * u ∉ R.nonunits) : IntermediateField.adjoin k {u} = ⊤ := by
  obtain ⟨_, _, hS⟩ := FF0 (k := k) (K := K) hK
  exact RRAux.adjoin_top_aux hS R hR π hπ u hu1 hu'

theorem exists_pole (hK : FFHyp k K) (R : ValuationSubring K) (hR : IsRat (k := k) R)
    (π : K) (hπ : IsUnif R π) (n : ℕ) (hn : 2 * Module.finrank k ↥(ffPluri k K 1) ≤ n)
    (hn1 : 1 ≤ n) : ∃ f ∈ Lpt R hR.1 π n, π ^ n * f ∉ R.nonunits := by
  obtain ⟨_, _, hS⟩ := FF0 (k := k) (K := K) hK
  exact RRAux.nongap_aux hS R hR π hπ n hn hn1

/-- 有理函数域（K = k(u)）的亏格为 0 -/
theorem ffPluri_zero_of_adjoin_top (hK : FFHyp k K) (u : K)
    (hu : IntermediateField.adjoin k {u} = ⊤) : Module.finrank k ↥(ffPluri k K 1) = 0 := by
  obtain ⟨t, htr, hdt, -⟩ := hK.sep
  have ht' : t ∈ IntermediateField.adjoin k {u} := by rw [hu]; exact IntermediateField.mem_top
  have htu : Transcendental k u := by
    intro halg
    apply htr
    haveI := IntermediateField.adjoin.finiteDimensional halg.isIntegral
    have hi : IsIntegral k (⟨t, ht'⟩ : IntermediateField.adjoin k {u}) := IsIntegral.of_finite k _
    exact (hi.map (IntermediateField.adjoin k {u}).val).isAlgebraic
  have hDu : KaehlerDifferential.D k K u ≠ 0 := by
    intro h0
    apply hdt
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) t).1 ht'
    have hD : ∀ p : k[X], KaehlerDifferential.D k K (aeval u p) = 0 := fun p => by
      rw [Derivation.map_aeval, h0, smul_zero]
    by_cases hs : aeval u s = 0
    · rw [hs, div_zero] at hrs
      exact absurd (hrs ▸ isAlgebraic_zero) htr
    · have e : t * aeval u s = aeval u r := by rw [hrs]; field_simp
      have := congrArg (KaehlerDifferential.D k K) e
      rw [Derivation.leibniz, hD, hD, smul_zero, zero_add] at this
      exact (smul_eq_zero.1 this).resolve_left hs
  let L := IntermediateField.adjoin k {u}
  let e : RatFunc k ≃ₐ[k] L := RatFunc.algEquivOfTranscendental u htu
  letI algK : Algebra (RatFunc k) K := ((algebraMap L K).comp e.toRingHom).toAlgebra
  haveI hsc : IsScalarTower k (RatFunc k) K := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    change algebraMap k K c = (algebraMap L K) (e (algebraMap k (RatFunc k) c))
    rw [e.commutes]
    rfl
  have hsurj : ∀ z : K, ∃ c : RatFunc k, algebraMap (RatFunc k) K c = z := by
    intro z
    have hz : z ∈ L := by
      show z ∈ IntermediateField.adjoin k {u}
      rw [hu]; exact IntermediateField.mem_top
    refine ⟨e.symm ⟨z, hz⟩, ?_⟩
    change ((e (e.symm ⟨z, hz⟩) : L) : K) = z
    rw [e.apply_symm_apply]
  haveI hfin : FiniteDimensional (RatFunc k) K := by
    refine ⟨⟨{1}, ?_⟩⟩
    rw [eq_top_iff]
    intro z _
    obtain ⟨c, rfl⟩ := hsurj z
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩
  have htt : tt k K = u := by
    change ((e RatFunc.X : L) : K) = u
    exact RatFunc.algEquivOfTranscendental_X u htu
  have hS : FFSetting k K :=
    { charZero := inferInstance
      fin := hfin
      dt_ne := by rw [htt]; exact hDu
      const := hK.const
      local_gen := fun R hR => hK.local_gen R hR.1 hR.2 }
  exact RRAux.g_zero_of_surj hS hsurj

/-- 函数域的每个位都有一致化元 -/
theorem exists_unif_of_place (hK : FFHyp k K) (R : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ R) (hR : R ≠ ⊤) : ∃ π : K, IsUnif R π := by
  obtain ⟨_, _, hS⟩ := FF0 (k := k) (K := K) hK
  exact exists_unif (FFP_dvr hS R ⟨hk, hR⟩)

end

end DLRR

namespace DLRR

open PluriRank Polynomial

/-- 纯代数：首一生成元 -/
theorem exists_monic_gen {k K ι : Type} [Field k] [Field K] [Algebra k K] (Δ : Finset ι)
    (O : ι → ValuationSubring K) (u : K) (hu : IntermediateField.adjoin k {u} = ⊤)
    (hk : ∀ y ∈ Δ, ∀ a : k, algebraMap k K a ∈ O y) (hne : ∀ y ∈ Δ, O y ≠ ⊤)
    (huO : ∀ y ∈ Δ, u ∈ O y) :
    ∃ f : k[X], f.Monic ∧ ∀ p : k[X], f ∣ p ↔ ∀ y ∈ Δ, aeval u p ∈ (O y).nonunits := by
  classical
  have hmem : ∀ y ∈ Δ, ∀ p : k[X], aeval u p ∈ O y := by
    intro y hy p
    induction p using Polynomial.induction_on with
    | C a => rw [aeval_C]; exact hk y hy a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a _ =>
      rw [map_mul, map_pow, aeval_C, aeval_X]
      exact mul_mem (hk y hy a) (pow_mem (huO y hy) _)
  let I : Ideal k[X] :=
    { carrier := {p | ∀ y ∈ Δ, aeval u p ∈ (O y).nonunits}, add_mem' := fun {a b} ha hb y hy => by
        rw [map_add]; exact add_mem (ha y hy) (hb y hy)
      zero_mem' := fun y hy => by rw [map_zero]; exact zero_mem _
      smul_mem' := fun c p hp y hy => by
        rw [smul_eq_mul, map_mul]; exact vs_mul_mem_nonunits (hmem y hy c) (hp y hy) }
  have hI : ∀ p, p ∈ I ↔ ∀ y ∈ Δ, aeval u p ∈ (O y).nonunits := fun p => Iff.rfl
  have hex : ∀ y ∈ Δ, ∃ p : k[X], p ≠ 0 ∧ aeval u p ∈ (O y).nonunits := by
    intro y hy
    by_contra hcon
    push_neg at hcon
    apply hne y hy
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ IntermediateField.adjoin k {u} := by rw [hu]; exact IntermediateField.mem_top
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) w).1 hw
    by_cases hs0 : aeval u s = 0
    · rw [hs0, div_zero]; exact zero_mem _
    · have hs : s ≠ 0 := by rintro rfl; simp at hs0
      rw [div_eq_mul_inv]
      exact mul_mem (hmem y hy r) (vs_unit_of_not_nonunits hs0 (hcon s hs))
  choose! P hP0 hPn using hex
  have hq0 : (∏ y ∈ Δ, P y) ≠ 0 := Finset.prod_ne_zero_iff.2 fun y hy => hP0 y hy
  have hqI : (∏ y ∈ Δ, P y) ∈ I := by
    rw [hI]
    intro y hy
    rw [map_prod, ← Finset.mul_prod_erase Δ _ hy, mul_comm]
    exact vs_mul_mem_nonunits (prod_mem fun z _ => hmem y hy (P z)) (hPn y hy)
  set g := Submodule.IsPrincipal.generator I with hg
  have hIg : I = Ideal.span {g} := (Ideal.span_singleton_generator I).symm
  have hg0 : g ≠ 0 := by
    intro h0
    apply hq0
    have : (∏ y ∈ Δ, P y) ∈ Ideal.span {g} := hIg ▸ hqI
    rwa [h0, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at this
  refine ⟨g * C g.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hg0, fun p => ?_⟩
  have hass : Associated g (g * C g.leadingCoeff⁻¹) :=
    associated_mul_unit_right g _
      (isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hg0))))
  rw [← hass.dvd_iff_dvd_left, ← Ideal.mem_span_singleton, ← hIg, hI]

end DLRR

namespace DLBridge

open AlgebraicGeometry CategoryTheory PluriRank PluriRankB4a

noncomputable section

section Stalk

variable {X : Scheme.{0}} [IsIntegral X]

lemma stalk_inj (y : X) : Function.Injective (algebraMap (X.presheaf.stalk y) X.functionField) :=
  IsFractionRing.injective _ _

lemma VA_iff (y : X) (hv : ValuationRing (X.presheaf.stalk y)) (z : X.functionField) :
    DLSpec.VA y z ↔ z ∈ (stalkVS y hv).nonunits := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    by_contra hc
    have hz0 : algebraMap _ X.functionField a ≠ 0 := by
      intro h; apply hc; rw [h]; exact (stalkVS y hv).nonunits.zero_mem
    obtain ⟨b, hb⟩ := (mem_stalkVS y hv _).1 (vs_unit_of_not_nonunits hz0 hc)
    apply (IsLocalRing.mem_maximalIdeal _).1 ha
    refine isUnit_iff_exists_inv.2 ⟨b, stalk_inj y ?_⟩
    rw [map_mul, hb, map_one, mul_inv_cancel₀ hz0]
  · intro hz
    obtain ⟨a, rfl⟩ := (mem_stalkVS y hv _).1 (vs_nonunits_mem hz)
    refine ⟨a, (IsLocalRing.mem_maximalIdeal _).2 fun hu => ?_, rfl⟩
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hbm : algebraMap _ X.functionField b ∈ stalkVS y hv := (mem_stalkVS y hv _).2 ⟨b, rfl⟩
    have h1 := vs_mul_mem_nonunits hbm hz
    rw [← map_mul, mul_comm, hb, map_one] at h1
    exact vs_one_not_mem_nonunits _ h1

lemma eq_generic_of_top (y : X) (hv : ValuationRing (X.presheaf.stalk y))
    (h : stalkVS y hv = ⊤) : y = genericPoint X := by
  have hsp : genericPoint X ⤳ y := (genericPoint_spec X).specializes trivial
  have hmem : genericPoint X ∈ Set.range (X.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]; exact hsp
  obtain ⟨p, hp⟩ := hmem
  have hunit : ∀ s : X.presheaf.stalk y, s ≠ 0 → IsUnit s := by
    intro s hs
    have hs' : algebraMap _ X.functionField s ≠ 0 := (map_ne_zero_iff _ (stalk_inj y)).2 hs
    have : (algebraMap _ X.functionField s)⁻¹ ∈ stalkVS y hv := h ▸ ValuationSubring.mem_top _
    obtain ⟨b, hb⟩ := (mem_stalkVS y hv _).1 this
    exact isUnit_iff_exists_inv.2 ⟨b, stalk_inj y (by rw [map_mul, hb, map_one, mul_inv_cancel₀ hs'])⟩
  have hpc : p = IsLocalRing.closedPoint _ := by
    apply PrimeSpectrum.ext
    apply le_antisymm (IsLocalRing.le_maximalIdeal p.isPrime.ne_top)
    intro s hs
    by_cases h0 : s = 0
    · rw [h0]; exact zero_mem _
    · exact absurd (hunit s h0) ((IsLocalRing.mem_maximalIdeal _).1 hs)
  rw [← hp, hpc, Scheme.fromSpecStalk_closedPoint]

/-- 两个 Spec V → Spec A 的态射，若在 Spec K 上相同（V ⊆ K 单射）则相同 -/
lemma spec_ext {V K A : CommRingCat.{0}} (ι : V ⟶ K) (hι : Function.Injective ι.hom)
    (f g : Spec V ⟶ Spec A) (h : Spec.map ι ≫ f = Spec.map ι ≫ g) : f = g := by
  rw [← Spec.map_preimage f, ← Spec.map_preimage g] at h ⊢
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have h2 := Spec.map_injective h
  congr 1
  ext c
  apply hι
  have := congrArg (fun φ => φ.hom c) h2
  simpa using this

variable {F : Type} [Field F]

lemma eq_of_range_eq (hom : X ⟶ Spec (.of F)) [IsSeparated hom]
    (y z : X) (V : ValuationSubring X.functionField)
    (hyV : ∀ w, w ∈ V ↔ w ∈ (algebraMap (X.presheaf.stalk y) X.functionField).range)
    (hzV : ∀ w, w ∈ V ↔ w ∈ (algebraMap (X.presheaf.stalk z) X.functionField).range) :
    y = z := by
  have bij : ∀ (w : X) (e : X.presheaf.stalk w →+* V),
      (∀ s, (e s : X.functionField) = algebraMap _ X.functionField s) →
      (∀ v : V, ∃ s, e s = v) → Function.Bijective e := by
    intro w e he hs
    refine ⟨fun a b hab => stalk_inj w ?_, fun v => hs v⟩
    rw [← he, ← he, hab]
  have mk : ∀ (w : X), (∀ t, t ∈ V ↔ t ∈ (algebraMap (X.presheaf.stalk w) X.functionField).range) →
      ∃ E : X.presheaf.stalk w ≃+* V, ∀ s, (E s : X.functionField) = algebraMap _ X.functionField s := by
    intro w hw
    let e : X.presheaf.stalk w →+* V :=
      (algebraMap (X.presheaf.stalk w) X.functionField).codRestrict V (fun s => (hw _).2 ⟨s, rfl⟩)
    have hs : ∀ v : V, ∃ s, e s = v := by
      rintro ⟨v, hv⟩
      obtain ⟨s, rfl⟩ := (hw _).1 hv
      exact ⟨s, rfl⟩
    exact ⟨RingEquiv.ofBijective e (bij w e (fun _ => rfl) hs), fun _ => rfl⟩
  obtain ⟨Ey, hEy⟩ := mk y hyV
  obtain ⟨Ez, hEz⟩ := mk z hzV
  let ly : Spec (.of V) ⟶ X := Spec.map (CommRingCat.ofHom Ey.toRingHom) ≫ X.fromSpecStalk y
  let lz : Spec (.of V) ⟶ X := Spec.map (CommRingCat.ofHom Ez.toRingHom) ≫ X.fromSpecStalk z
  let ι : CommRingCat.of V ⟶ CommRingCat.of X.functionField :=
    CommRingCat.ofHom (algebraMap V X.functionField)
  have c1 : ∀ (w : X) (E : X.presheaf.stalk w ≃+* V),
      (∀ s, (E s : X.functionField) = algebraMap _ X.functionField s) →
      Spec.map ι ≫ Spec.map (CommRingCat.ofHom E.toRingHom) ≫ X.fromSpecStalk w =
        X.fromSpecStalk (genericPoint X) := by
    intro w E hE
    have hsp : genericPoint X ⤳ w := (genericPoint_spec X).specializes trivial
    rw [← Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom E.toRingHom ≫ ι = X.presheaf.stalkSpecializes hsp := by
      ext s
      exact hE s
    rw [this, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have cy : Spec.map ι ≫ ly = X.fromSpecStalk (genericPoint X) := c1 y Ey hEy
  have cz : Spec.map ι ≫ lz = X.fromSpecStalk (genericPoint X) := c1 z Ez hEz
  have hinj : Function.Injective ι.hom := Subtype.val_injective
  have sq : CommSq (X.fromSpecStalk (genericPoint X)) (Spec.map ι) hom (ly ≫ hom) :=
    ⟨by rw [← cy, Category.assoc]⟩
  let S : ValuativeCommSq hom :=
    { R := V, K := X.functionField, i₁ := X.fromSpecStalk (genericPoint X), i₂ := ly ≫ hom,
      commSq := sq }
  have hz2 : lz ≫ hom = ly ≫ hom := by
    apply spec_ext ι hinj
    calc Spec.map ι ≫ lz ≫ hom = (Spec.map ι ≫ lz) ≫ hom := (Category.assoc _ _ _).symm
      _ = (Spec.map ι ≫ ly) ≫ hom := by rw [cz, cy]
      _ = Spec.map ι ≫ ly ≫ hom := Category.assoc _ _ _
  let Ly : S.commSq.LiftStruct := ⟨ly, cy, rfl⟩
  let Lz : S.commSq.LiftStruct := ⟨lz, cz, hz2⟩
  have hsub := IsSeparated.valuativeCriterion hom S
  have hl : ly = lz := congrArg CommSq.LiftStruct.l (hsub.elim Ly Lz)
  let pt : Spec (.of V) := IsLocalRing.closedPoint V
  have hpt : ∀ (w : X) (E : X.presheaf.stalk w ≃+* V),
      X.fromSpecStalk w (Spec.map (CommRingCat.ofHom E.toRingHom) pt) = w := by
    intro w E
    rw [Spec.map_apply]
    haveI : IsLocalHom E.toRingHom := ⟨fun a ha => (isUnit_map_iff E a).1 ha⟩
    have : PrimeSpectrum.comap (CommRingCat.ofHom E.toRingHom).hom (IsLocalRing.closedPoint V) =
        IsLocalRing.closedPoint _ :=
      IsLocalRing.comap_closedPoint E.toRingHom
    rw [this, Scheme.fromSpecStalk_closedPoint]
  have h1 : ly pt = y := hpt y Ey
  have h2 : lz pt = z := hpt z Ez
  rw [← h1, ← h2, hl]

lemma eq_of_stalkVS_eq (hom : X ⟶ Spec (.of F)) [IsSeparated hom]
    (y z : X) (hy : ValuationRing (X.presheaf.stalk y)) (hz : ValuationRing (X.presheaf.stalk z))
    (h : stalkVS y hy = stalkVS z hz) : y = z :=
  eq_of_range_eq hom y z (stalkVS y hy) (fun w => mem_stalkVS y hy w)
    (fun w => by rw [h]; exact mem_stalkVS z hz w)


lemma pt_residue (hom : X ⟶ Spec (.of F)) (x : DLSpec.Pt F X hom) (c : F) :
    (Scheme.stalkClosedPointTo x.1).hom
      (((Scheme.ΓSpecIso (.of F)).inv ≫ hom.appTop ≫
        X.presheaf.germ ⊤ (x.1 (IsLocalRing.closedPoint F)) trivial).hom c) = c := by
  have e1 := Scheme.Hom.germ_stalkMap x.1 ⊤ (IsLocalRing.closedPoint F) trivial
  have e2 : hom.appTop ≫ x.1.app ⊤ = 𝟙 _ := by
    change (x.1 ≫ hom).appTop = _
    rw [x.2]; rfl
  have e3 := germ_stalkClosedPointIso_hom (CommRingCat.of F)
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ hom.appTop ≫
      X.presheaf.germ ⊤ (x.1 (IsLocalRing.closedPoint F)) trivial ≫
        x.1.stalkMap (IsLocalRing.closedPoint F) ≫ (stalkClosedPointIso (.of F)).hom = 𝟙 _ := by
    have e1' : X.presheaf.germ ⊤ (x.1 (IsLocalRing.closedPoint F)) trivial ≫
        x.1.stalkMap (IsLocalRing.closedPoint F) ≫ (stalkClosedPointIso (.of F)).hom =
          x.1.app ⊤ ≫ (Spec (.of F)).presheaf.germ (x.1 ⁻¹ᵁ ⊤) (IsLocalRing.closedPoint F)
            trivial ≫ (stalkClosedPointIso (.of F)).hom := by
      rw [← Category.assoc, e1, Category.assoc]
    have e2' : ∀ {Z : CommRingCat} (g : Γ(Spec (.of F), x.1 ⁻¹ᵁ ⊤) ⟶ Z),
        hom.appTop ≫ x.1.app ⊤ ≫ g = g := fun g => by
      rw [← Category.assoc, e2]; exact Category.id_comp _
    rw [e1', e2']
    erw [e3]
    exact Iso.inv_hom_id _
  have := congrArg (fun φ => φ.hom c) key
  exact this

end Stalk

section Bridge

open DLRR

variable {X : Scheme.{0}} [IsIntegral X] {F : Type} [Field F]

lemma alg_mem_stalk (hom : X ⟶ Spec (.of F)) (y : X) (hv : ValuationRing (X.presheaf.stalk y))
    (a : F) :
    letI := DLSpec.A F X hom
    algebraMap F X.functionField a ∈ stalkVS y hv := by
  letI := DLSpec.A F X hom
  exact (mem_stalkVS y hv _).2 ⟨_, ParshinGSFS.stalk_algebraMap_germ ⊤ trivial y trivial
    (((Scheme.ΓSpecIso (.of F)).inv ≫ hom.appTop).hom a)⟩

theorem isRat_pt (hom : X ⟶ Spec (.of F)) (x : DLSpec.Pt F X hom)
    (hv : ValuationRing (X.presheaf.stalk (x.1 (IsLocalRing.closedPoint F))))
    (ht : letI := DLSpec.A F X hom; ∃ t : X.functionField, Transcendental F t) :
    letI := DLSpec.A F X hom
    IsRat (k := F) (stalkVS (x.1 (IsLocalRing.closedPoint F)) hv) := by
  letI := DLSpec.A F X hom
  let cs : F →+* X.presheaf.stalk (x.1 (IsLocalRing.closedPoint F)) :=
    ((Scheme.ΓSpecIso (.of F)).inv ≫ hom.appTop ≫
        X.presheaf.germ ⊤ (x.1 (IsLocalRing.closedPoint F)) trivial).hom
  have hcs : ∀ c, algebraMap _ X.functionField (cs c) = algebraMap F X.functionField c :=
    fun c => ParshinGSFS.stalk_algebraMap_germ ⊤ trivial _ trivial
      (((Scheme.ΓSpecIso (.of F)).inv ≫ hom.appTop).hom c)
  have h3 : ∀ z ∈ stalkVS (x.1 (IsLocalRing.closedPoint F)) hv, ∃ c : F,
      z - algebraMap F X.functionField c ∈
        (stalkVS (x.1 (IsLocalRing.closedPoint F)) hv).nonunits := by
    intro z hz
    obtain ⟨s, rfl⟩ := (mem_stalkVS _ hv _).1 hz
    refine ⟨(Scheme.stalkClosedPointTo x.1).hom s, ?_⟩
    rw [← DLBridge.VA_iff]
    refine ⟨s - cs ((Scheme.stalkClosedPointTo x.1).hom s), ?_, by rw [map_sub, hcs]⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.map (Scheme.stalkClosedPointTo x.1).hom
    rw [map_sub, pt_residue hom x, sub_self] at this
    exact not_isUnit_zero this
  refine ⟨fun a => alg_mem_stalk hom _ hv a, ?_, h3⟩
  intro htop
  obtain ⟨t, ht⟩ := ht
  obtain ⟨c, hc⟩ := h3 t (by rw [htop]; exact ValuationSubring.mem_top _)
  have hne : t - algebraMap F X.functionField c ≠ 0 := by
    intro h0; apply ht; rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap c
  have hinv : (t - algebraMap F X.functionField c)⁻¹ ∈ stalkVS _ hv := by
    rw [htop]; exact ValuationSubring.mem_top _
  have := vs_mul_mem_nonunits hinv hc
  rw [inv_mul_cancel₀ hne] at this
  exact vs_one_not_mem_nonunits _ this

end Bridge

end

end DLBridge

namespace DLSpec

open AlgebraicGeometry CategoryTheory PluriRank PluriRankB4a DLRR DLBridge

theorem gn_eq_ffPluri (F : Type) [Field F] [NumberField F] (X : Sch)
    (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (hs : AlgebraicGeometry.SmoothOfRelativeDimension 1 hom) (hp : AlgebraicGeometry.IsProper hom)
    (hi : AlgebraicGeometry.GeometricallyIntegral hom) :
    letI _ : AlgebraicGeometry.IsIntegral X :=
      AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
    letI _ : Algebra F X.functionField := A F X hom
    gn F X hom hi = Module.finrank F ↥(ffPluri F X.functionField 1) := by
  letI _ : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI _ : Algebra F X.functionField := A F X hom
  have h1 := B3_one F X
  have h2 := pluri_eq (k := F) hom 1
  have h3 : Module.finrank F ↥(regPluri F X 1) =
      Module.finrank F ↥(ffPluri F X.functionField 1) := by
    rw [show regPluri F X 1 = ffPluri F X.functionField 1 from h2]
  exact h1.symm.trans h3

/-- 块 D：亏格 0 ⇒ 存在坐标函数 u（单极点在 x）及其 f。 -/
theorem exists_poly_of_gn_zero (F : Type) [Field F] [NumberField F] (X : Sch)
    (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (hs : AlgebraicGeometry.SmoothOfRelativeDimension 1 hom) (hp : AlgebraicGeometry.IsProper hom)
    (hi : AlgebraicGeometry.GeometricallyIntegral hom) (x : Pt F X hom) (Δ : Finset X)
    (hcl : ∀ y ∈ Δ, IsClosed {y}) (hoff : x.1 (IsLocalRing.closedPoint F) ∉ Δ)
    (h0 : gn F X hom hi = 0) :
    letI _ : AlgebraicGeometry.IsIntegral X :=
      AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
    letI _ : Algebra F X.functionField := A F X hom
    ∃ u f, Poly F X hom inferInstance inferInstance x Δ u f := by
  letI _ : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI _ : Algebra F X.functionField := A F X hom
  haveI := hs
  haveI := hp
  haveI := hi
  obtain ⟨hK, -⟩ := B4a_toFF F X hom
  have hg : Module.finrank F ↥(ffPluri F X.functionField 1) = 0 := by
    rw [← gn_eq_ffPluri F X hom hs hp hi]; exact h0
  have hv : ∀ y : X, ValuationRing (X.presheaf.stalk y) := fun y => curve_stalk_valuation hom y
  have ht : ∃ t : X.functionField, Transcendental F t := by
    obtain ⟨t, ht, -, -⟩ := hK.sep; exact ⟨t, ht⟩
  have hR := isRat_pt hom x (hv _) ht
  obtain ⟨u, hu1, hu2, hu3⟩ := genus_zero_coord hK _ hR hg
  have hkO : ∀ (y : X) (a : F), algebraMap F X.functionField a ∈ stalkVS y (hv y) :=
    fun y a => alg_mem_stalk hom y (hv y) a
  have hne : ∀ y ∈ Δ, stalkVS y (hv y) ≠ ⊤ := by
    intro y hy htop
    have hyg := eq_generic_of_top y (hv y) htop
    have hsp : genericPoint X ⤳ x.1 (IsLocalRing.closedPoint F) :=
      (genericPoint_spec X).specializes trivial
    rw [← hyg, specializes_iff_mem_closure, (hcl y hy).closure_eq] at hsp
    exact hoff ((Set.mem_singleton_iff.1 hsp) ▸ hy)
  have huO : ∀ y ∈ Δ, u ∈ stalkVS y (hv y) := by
    intro y hy
    by_contra hu
    have heq : stalkVS y (hv y) = stalkVS (x.1 (IsLocalRing.closedPoint F)) (hv _) := by
      by_contra hneq
      exact hu (hu3 _ (hkO y) (hne y hy) hneq)
    have := eq_of_stalkVS_eq hom y _ _ _ heq
    exact hoff (this ▸ hy)
  obtain ⟨f, hfm, hf⟩ := exists_monic_gen Δ (fun y => stalkVS y (hv y)) u hu1
    (fun y _ => hkO y) hne huO
  refine ⟨u, f, hu1, hu2, hfm, fun p => ?_⟩
  rw [hf p]
  exact forall₂_congr fun y _ => (VA_iff y (hv y) _).symm

end DLSpec
