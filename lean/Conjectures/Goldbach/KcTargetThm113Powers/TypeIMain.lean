import Conjectures.Goldbach.KcTargetThm113Powers.RoughMobius84
import Conjectures.Goldbach.KcTargetThm113Powers.TypeIProgressions
import Conjectures.Goldbach.KcTargetThm113Powers.TypeIBrun
import Conjectures.Goldbach.KcTargetThm113Powers.TypeIDegenerate

open Finset Filter ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
open KcOmegaTargetModmV2.PrincipalMuPhi KcOmegaTargetModmV2.PrincipalRoughBounds
open GoldbachPreparation.RoughMobius84

namespace GoldbachPreparation.TypeIMain
noncomputable section

def domain (N Z W : ℕ) : Finset ℕ :=
  (Icc 1 W).filter (fun d => d.Coprime N ∧ isRoughZ Z d)
def coeff (d : ℕ) : ℝ := (μ d:ℝ) / (d.totient:ℝ)
def lam (m : ℕ) : ℝ := vonMangoldt m / (m.totient:ℝ)

/-- Principal row after Step 3, with the exact logarithm log(v/h),
the h=d versus h=d*m choices and the coprimality surviving Step 1. -/
def B (N Z U V v : ℕ) : ℝ :=
  (∑ d ∈ domain N Z U, coeff d*(Real.log v-Real.log d)) -
  ∑ m ∈ domain N Z V, lam m * ∑ d ∈ (domain N Z U).filter (fun d => d.Coprime m), coeff d

lemma lam_mass {N Z V : ℕ} (hN : 1 ≤ N) (hV : V ≤ N) :
    ∑ m ∈ domain N Z V, lam m ≤ Real.log N * (Real.exp 1 * (1 + Real.log N)) := by
  have hL := Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N:ℝ))
  have ss : domain N Z V ⊆ Icc 1 N := ((Finset.filter_subset _ _).trans (Finset.Icc_subset_Icc_right hV))
  calc _ ≤ ∑ m ∈ domain N Z V, Real.log N * (1/(m.totient:ℝ)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hi := Finset.mem_Icc.mp (ss hm)
          rw [lam,mul_one_div]
          exact div_le_div_of_nonneg_right (vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast hi.1) (by exact_mod_cast hi.2))) (by positivity)
       _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg ss
            (by intros; positivity)).trans (ExceptionalModuli.sum_inv_totient_le N hN)) hL

lemma excluded_power {m : ℕ} (hm : vonMangoldt m ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ∀ d : ℕ, d.Coprime m ↔ d.Coprime p := by
  obtain ⟨p,k,hp,hk,rfl⟩ := vonMangoldt_ne_zero_iff.mp hm
  exact ⟨p,Nat.prime_iff.mpr hp,fun d => ⟨fun h => h.of_dvd_right (dvd_pow_self p hk.ne'),
    fun h => h.pow_right k⟩⟩

theorem evaluated_principal_rows (ζ A : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ U V v : ℕ, Even N → (N:ℝ)^(3/100:ℝ) ≤ U → U ≤ N → V ≤ N → 1 ≤ v → v ≤ N →
        |B N Z U V v - (S0 N / E1 Z N)| ≤ C * L^(-A) := by
  obtain ⟨D,hD,close⟩ := lemma84 ζ (A+2) hζ hζ1 (by linarith)
  obtain ⟨F,hF,extra⟩ := lemma84_extra_prime ζ (A+2) hζ hζ1 (by linarith)
  refine ⟨2*D + 2*Real.exp 1*F,by positivity,?_⟩
  have growth := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [close,extra,eventually_ge_atTop (2:ℕ),growth.eventually_ge_atTop 1]
    with N hc hf h2 hL
  dsimp only
  intro U V v he hU hUN hVN hv hvN
  let L := Real.log (N:ℝ)
  let Z := ⌊Real.exp (L^ζ)⌋₊
  let η := L^(-(A+2))
  have l1 : 1 ≤ L := hL
  have lp : 0 < L := by linarith
  have ep : 0 ≤ η := Real.rpow_nonneg lp.le _
  have main := hc N U h2 he (by nlinarith) hU hUN
  have hμ : |∑ d ∈ domain N Z U, coeff d| ≤ D*η := main.1
  let logSum := ∑ d ∈ domain N Z U, -(μ d:ℝ)*Real.log d/(d.totient:ℝ)
  have hlog : |logSum - S0 N / E1 Z N| ≤ D*η := main.2
  have hlogv := Real.log_le_log (by exact_mod_cast hv : (0:ℝ)<v) (by exact_mod_cast hvN : (v:ℝ)≤N)
  have logv0 := Real.log_nonneg (by exact_mod_cast hv : 1 ≤ (v:ℝ))
  have row (m) (hm : m ∈ domain N Z V) :
      |lam m*(∑ d ∈ (domain N Z U).filter (fun d => d.Coprime m), coeff d)| ≤ lam m*(F*η) := by
    by_cases h0 : vonMangoldt m = 0
    · simp [lam,h0]
    obtain ⟨p,hp,eq⟩ := excluded_power h0
    have hFilter : (domain N Z U).filter (fun d => d.Coprime m) =
        (Icc 1 U).filter (fun d => d.Coprime N ∧ d.Coprime p ∧ isRoughZ Z d) := by
      ext d
      simp only [domain,Finset.mem_filter,eq]
      tauto
    rw [abs_mul,abs_of_nonneg (show 0 ≤ lam m by exact div_nonneg vonMangoldt_nonneg (by positivity)),hFilter]
    exact mul_le_mul_of_nonneg_left (hf U p he hp hU hUN)
      (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
  let tail := ∑ m ∈ domain N Z V, lam m*∑ d ∈ (domain N Z U).filter (fun d => d.Coprime m), coeff d
  have hbnd : |tail| ≤ (2*Real.exp 1*L^2)*(F*η) := by
    calc _ ≤ ∑ m ∈ domain N Z V, |lam m*∑ d ∈ (domain N Z U).filter (fun d => d.Coprime m), coeff d| :=
            Finset.abs_sum_le_sum_abs .. 
         _ ≤ ∑ m ∈ domain N Z V, lam m*(F*η) := Finset.sum_le_sum row
         _ ≤ _ := by
           rw [← Finset.sum_mul]
           apply mul_le_mul_of_nonneg_right _ (mul_nonneg hF.le ep)
           apply (lam_mass (by omega) hVN).trans
           change L*(Real.exp 1*(1+L)) ≤ _
           have hx := mul_le_mul_of_nonneg_left (show 1+L ≤ 2*L by linarith)
             (mul_nonneg lp.le (Real.exp_pos 1).le)
           linarith
  have id : (∑ d ∈ domain N Z U, coeff d*(Real.log v-Real.log d)) =
      Real.log v * (∑ d ∈ domain N Z U, coeff d) + logSum := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro d _; unfold coeff; ring
  have powid : L^2 * η = L^(-A) := by
    dsimp [η]; rw [← Real.rpow_two,← Real.rpow_add lp]; congr 1; ring
  have geom : 1 ≤ L^2 := one_le_pow₀ l1
  have lupper : L ≤ L^2 := le_self_pow₀ l1 (by decide)
  have hvbd : |Real.log v*(∑ d ∈ domain N Z U, coeff d)| ≤ L^2*(D*η) := by
    rw [abs_mul, abs_of_nonneg logv0]
    exact mul_le_mul (hlogv.trans lupper) hμ (abs_nonneg _) (sq_nonneg _)
  have hlbd := hlog.trans (le_mul_of_one_le_left (mul_nonneg hD.le ep) geom)
  change |(∑ d ∈ domain N Z U, coeff d*(Real.log v-Real.log d)) - tail - S0 N/E1 Z N| ≤ _
  rw [id,show Real.log v*(∑ d ∈ domain N Z U, coeff d)+logSum-tail-S0 N/E1 Z N =
      (Real.log v*(∑ d ∈ domain N Z U, coeff d)+(logSum-S0 N/E1 Z N))-tail by ring]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le ..) hbnd).trans
  apply (add_le_add (add_le_add hvbd hlbd) le_rfl).trans_eq
  change _ = (2*D+2*Real.exp 1*F)*L^(-A)
  rw [← powid]; ring

/-- Completed local main term, summed over the *same* prime samples q and
multiplier family. Take b(q)=log q on the central interval to recover the
prime log-weight on the right of Proposition 10.4. No averaging over targets. -/
theorem family_principal (ζ A : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ (U V : ℕ) (family : Finset ℕ) (Q : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      Even N → (N:ℝ)^(3/100:ℝ) ≤ U → U ≤ N → V ≤ N →
      (∀ a ∈ family, 1 ≤ a ∧ a.Coprime N ∧ (∀ p ∈ a.primeFactors, p ≤ Z)) →
      (∀ a ∈ family, ∀ q ∈ Q a, 1 ≤ q ∧ a*q < N ∧ |w a q| ≤ L) →
      |(∑ a ∈ family, ∑ q ∈ Q a, w a q * E1 Z (N*a) * B N Z U V (N-a*q)) -
       (∑ a ∈ family, S0 (N*a) * ∑ q ∈ Q a, w a q)| ≤
       C*(N:ℝ)*L^(-A)*(∑ a ∈ family, 1/(a:ℝ)) := by
  obtain ⟨C,hC,hstep⟩ := evaluated_principal_rows ζ (A+1) hζ hζ1 (by linarith)
  refine ⟨C,hC,?_⟩
  have gr := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hstep,gr.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N hb hL hN
  dsimp only
  intro U V fam Q w he hu huN hvN ha hq
  let L := Real.log (N:ℝ)
  let Z := ⌊Real.exp (L^ζ)⌋₊
  have lp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [← Finset.sum_sub_distrib]
  have one (a) (hm : a ∈ fam) :
      |(∑ q ∈ Q a, w a q * E1 Z (N*a) * B N Z U V (N-a*q)) -
        S0 (N*a)*∑ q ∈ Q a, w a q| ≤ C*(N:ℝ)*L^(-A)*(1/(a:ℝ)) := by
    obtain ⟨ap,ac,ar⟩ := ha a hm
    have hE := E1_pos (z := Z) (he.mul_right a)
    have hE1 : E1 Z (N*a) ≤ 1 := by
      unfold E1
      apply le_trans (Finset.prod_le_prod₀ (g := fun _ => (1:ℝ)) ?_ ?_) (by simp)
      · intro p hp
        have ppr := (Finset.mem_filter.mp hp).2.1
        have h2 : (2:ℝ) ≤ p := by exact_mod_cast ppr.two_le
        apply sub_nonneg.mpr
        exact (div_le_one (by linarith)).mpr (by linarith)
      · intro p hp
        have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
        exact sub_le_self _ (div_nonneg zero_le_one (by linarith))
    have qcard : ((Q a).card:ℝ) ≤ (N:ℝ)/a := by
      have qt : Q a ⊆ Icc 1 (N/a) := by
        intro q hq'
        obtain ⟨hq1,hle,_⟩ := hq a hm q hq'
        exact Finset.mem_Icc.mpr ⟨hq1,(Nat.le_div_iff_mul_le ap).mpr (by simpa [mul_comm] using hle.le)⟩
      have hnat : (Q a).card ≤ N/a := (Finset.card_le_card qt).trans_eq (by simp)
      exact (show ((Q a).card:ℝ) ≤ ((N/a:ℕ):ℝ) by exact_mod_cast hnat).trans Nat.cast_div_le
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ _q ∈ Q a, L*(C*L^(-(A+1))) := by
            apply Finset.sum_le_sum
            intro q hq'
            have qfacts := hq a hm q hq'
            have eq := marked_main_term hN he ap ac ar
            rw [← eq,show w a q*E1 Z (N*a)*B N Z U V (N-a*q) -
              E1 Z (N*a)*(S0 N/E1 Z N)*w a q =
              (w a q*E1 Z (N*a))*(B N Z U V (N-a*q) - S0 N/E1 Z N) by ring,abs_mul]
            apply mul_le_mul _ (hb U V (N-a*q) he hu huN hvN (by omega) (Nat.sub_le ..))
              (abs_nonneg _) lp.le
            rw [abs_mul,abs_of_pos hE]
            exact (mul_le_mul qfacts.2.2 hE1 hE.le lp.le).trans_eq (mul_one _)
         _ ≤ _ := by
           rw [Finset.sum_const,nsmul_eq_mul]
           have pId : L * L^(-(A+1)) = L^(-A) := by
             rw [mul_comm,← Real.rpow_add_one lp.ne']; congr 1; ring
           calc _ ≤ ((N:ℝ)/a)*(L*(C*L^(-(A+1)))) := mul_le_mul_of_nonneg_right qcard (by positivity)
                _ = _ := by rw [← pId]; ring
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum one

end
end GoldbachPreparation.TypeIMain
