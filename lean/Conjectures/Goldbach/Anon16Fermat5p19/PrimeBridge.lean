import Conjectures.Goldbach.Anon16Fermat5p19.DegreeOne
import Conjectures.Goldbach.Anon16Fermat5p19.PrimeAggregate
import Conjectures.Goldbach.Anon16Fermat5p19.PrimeTilt
import Conjectures.Goldbach.Anon16Fermat5p19.EulerNorm

namespace Fermat519.Euler
open NumberField Fermat519.Strip Fermat519.Analytic Fermat519.NormCert Real
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem cutoff_log : log 8192 = 13 * log 2 := by
  rw [show (8192:ℝ) = 2^13 by norm_num, log_pow]
  norm_num

private theorem cutoff_nonneg (χ : ClassGroup (𝓞 K) →* ℂ)
    (hsmall : ∀ I : (Ideal (𝓞 K))⁰, I.val.IsPrime → I.val.absNorm < 8192 →
        χ (ClassGroup.mk0 I) = 1) (i : Index K) :
    0 ≤ termCut Y (H χ) (1001/1000) (13*log 2) i := by
  refine termCut_nonneg (by norm_num) (by positivity) (by linarith [Y_bound i]) ?_
  intro hy
  have hn : 1 < (i.1.asIdeal.absNorm:ℝ) := by exact_mod_cast prime_norm i.1
  have hl : log (i.1.asIdeal.absNorm:ℝ) < log 8192 := by
    rw [cutoff_log]
    exact lt_of_le_of_lt (le_mul_of_one_le_left (log_pos hn).le
      (show 1 ≤ (i.2:ℝ)+1 by simp)) hy
  have hs : i.1.asIdeal.absNorm < 8192 := by
    exact_mod_cast ((log_lt_log_iff (by linarith : 0 < (i.1.asIdeal.absNorm:ℝ))
      (by norm_num : 0 < (8192:ℝ))).mp hl)
  rw [H, hsmall (primeIdeal i.1) i.1.isPrime hs, Complex.one_re, one_pow]
  positivity

private theorem prime_at (χ : ClassGroup (𝓞 K) →* ℂ) {p m : ℕ} (P : Place K)
    (hp : P.asIdeal.absNorm = p) (hc : ClassGroup.mk0 (primeIdeal P) = 1)
    (hm : 1 ≤ m) (hu : p^m < 8192) :
    (99/100:ℝ) * primeTerm p m ≤
      2*termCut Y (H χ) (1001/1000) (13*log 2) (P,m-1) := by
  have hn : 1 < (p:ℝ) := by exact_mod_cast (prime_norm P).trans_eq hp
  have hm' : ((m-1:ℕ):ℝ)+1 = m := by exact_mod_cast Nat.sub_add_cancel hm
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hp0 : 0 < (p:ℝ) := by linarith
  have hY : Y (P,m-1) = (m:ℝ)*log p := by simp only [Y,hp,hm']
  have hH : H χ (P,m-1) = 1/(m:ℝ) := by simp only [H,hc, map_one, Complex.one_re, one_pow,hm']
  have hl : (m:ℝ)*log p ≤ 13*log 2 := by
    rw [← cutoff_log, ← log_pow]
    exact (Real.log_lt_log (by positivity) (show (p:ℝ)^m < 8192 by exact_mod_cast hu)).le
  have he : exp ((m:ℝ)*log p) = ↑(p^m:ℕ) := by rw [exp_nat_mul,exp_log hp0,Nat.cast_pow]
  have h := primeMultiplier (mul_nonneg hm0.le (log_pos hn).le) hl
  rw [he] at h
  have ht : 0 ≤ tent (13*log 2) ((m:ℝ)*log p) := le_max_right _ _
  have hr := mul_le_mul_of_nonneg_right h
    (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (log_pos hn).le) ht)
  rw [primeTerm,termCut,eTerm,Strip.coeff,hY,hH]
  convert hr using 1
  · ring
  · field_simp

open scoped Classical
private abbrev ps := (Finset.Ico 2 8192).filter (fun p => Nat.Prime p ∧ p % 19≠1)
private abbrev ms (p : ℕ) := (Finset.Icc 1 12).filter (fun m => p^m < 8192)

private def mkP (p : ps) : NeededPrime :=
  ⟨p.val,(Finset.mem_filter.mp p.property).2.1,
    (Finset.mem_Ico.mp (Finset.mem_filter.mp p.property).1).2,
    (Finset.mem_filter.mp p.property).2.2⟩

private theorem prime_collect {α : Type*} (f : NeededPrime ↪ α)
    (g : α × ℕ → ℝ) (hs : Summable g) (hn : ∀ i, 0 ≤ g i)
    (hlo : ∀ (p : NeededPrime) (m : ℕ), 0 < m → p.val^m < 8192 →
      (99/100:ℝ)*primeTerm p.val m ≤ 2*g (f p,m-1)) :
    (99/100:ℝ)*(141270660/10000000) ≤ 2 * ∑' i, g i := by
  have h : (99/100:ℝ)*(141270660/10000000) ≤ (99/100:ℝ) * ∑ p ∈ ps, ∑ m ∈ ms p, primeTerm p m := by
    have ha := prime_sum_lower
    change 141270660/10000000 ≤ ∑ p ∈ ps, ∑ m ∈ ms p, primeTerm p m at ha
    linarith
  rw [hs.tsum_prod]
  apply h.trans
  rw [Finset.mul_sum, ← Finset.sum_attach]
  let E : ps ↪ α := ⟨fun p => f (mkP p),fun a b he => Subtype.ext
    (congrArg (fun p : NeededPrime => p.val) (f.injective he))⟩
  have hsum := hs.prod.sum_le_tsum (ps.attach.map E) (fun i _ => tsum_nonneg fun j => hn (i,j))
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.sum_map,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  let e (m : ℕ) := m - 1
  have he : Set.InjOn e (ms p.val) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hb' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    unfold e at hab
    omega
  have hsum' := (hs.prod_factor (E p)).sum_le_tsum ((ms p.val).image e)
    (fun m _ => hn (E p,m))
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum' (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.sum_image he,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm => hlo (mkP p) m
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1 (Finset.mem_filter.mp hm).2

theorem class_lower (hd : Module.finrank ℚ K = 19) {b : 𝓞 K} (hb : b^19=2)
    (χ : ClassGroup (𝓞 K) →* ℂ)
    (hsmall : ∀ I : (Ideal (𝓞 K))⁰, I.val.IsPrime → I.val.absNorm < 8192 →
        χ (ClassGroup.mk0 I) = 1)
    (hsum : Summable (termCut Y (H χ) (1001/1000) (13*log 2))) :
    (99/100:ℝ)*(141270660/10000000) ≤ 2*(∑' i,
      termCut Y (H χ) (1001/1000) (13*log 2) i) := by
  obtain ⟨f,hf,hc⟩ := selected_small_spectrum hd hb
  refine prime_collect f _ hsum (cutoff_nonneg χ hsmall) ?_
  intro p m hm hu
  exact prime_at χ (f p) (hf p) (hc p) hm hu

end Fermat519.Euler
