import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.PrimeProduct
open scoped Topology
open Real Set Filter
namespace GouDivisorBound
noncomputable section

theorem linear_power {δ:ℝ} (hδ:0<δ):∃A:ℝ,1≤A ∧ ∀p e:ℕ,2≤p →
    (e:ℝ)+1≤A*((p:ℝ)^e)^δ := by
  let c:=Real.log 2*δ
  have hc:0<c:=by dsimp [c]; positivity
  refine ⟨1+c⁻¹,by have := inv_pos.mpr hc; linarith,?_⟩
  intro p e hp
  have he:0≤(e:ℝ):=by positivity
  have hE:1≤Real.exp (c*(e:ℝ)):=Real.one_le_exp_iff.mpr (mul_nonneg hc.le he)
  have hEe:(e:ℝ)≤c⁻¹*Real.exp (c*(e:ℝ)):=by
    have hh:=Real.add_one_le_exp (c*(e:ℝ))
    rw [mul_comm,← div_eq_mul_inv]
    apply (le_div_iff₀ hc).mpr
    simpa only [div_eq_mul_inv,mul_comm] using (show (e:ℝ)*c≤Real.exp (c*(e:ℝ)) by nlinarith)
  have hb:Real.exp (c*(e:ℝ))≤((p:ℝ)^e)^δ:=by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity : 0≤(p:ℝ)),Real.rpow_def_of_pos (by exact_mod_cast (show 0<p by omega))]
    apply Real.exp_le_exp.mpr
    have hl:Real.log 2≤Real.log (p:ℝ):=Real.log_le_log (by norm_num) (by exact_mod_cast hp)
    dsimp [c]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg he hδ.le)]
  calc
    _ ≤ (1+c⁻¹)*Real.exp (c*(e:ℝ)):=by nlinarith
    _ ≤ _:=mul_le_mul_of_nonneg_left hb (by positivity)

theorem count_bound {ε:ℝ} (hε:0<ε):∃C:ℝ,0<C ∧ ∀n:ℕ,0<n →
    (n.divisors.card:ℝ)≤C*(n:ℝ)^ε := by
  obtain ⟨A,hA,hlin⟩:=linear_power (show 0<ε/2 by positivity)
  obtain ⟨C,hC,hprod⟩:=GouPrimeProduct.bound hA (show 0<ε/2 by positivity)
  refine ⟨C,hC,?_⟩
  intro n hn
  let f:ℕ→ℝ:=fun p=>((n.factorization p:ℝ)+1)/((p:ℝ)^(n.factorization p))^(ε/2)
  have hf:∀p∈n.primeFactors,0≤f p ∧ f p≤A:=by
    intro p hp
    have hpp:2≤p:=(Nat.prime_of_mem_primeFactors hp).two_le
    have hpos:0<((p:ℝ)^n.factorization p)^(ε/2):=Real.rpow_pos_of_pos (pow_pos (by exact_mod_cast (show 0<p by omega)) _) _
    exact ⟨by dsimp [f]; positivity,(div_le_iff₀ hpos).mpr (hlin p (n.factorization p) hpp)⟩
  have hh:=hprod n hn f hf
  have hpow:(∏p∈n.primeFactors,((p:ℝ)^n.factorization p)^(ε/2))=(n:ℝ)^(ε/2):=by
    have he (S:Finset ℕ):(∏p∈S,((p:ℝ)^n.factorization p)^(ε/2))=(∏p∈S,(p:ℝ)^n.factorization p)^(ε/2):=by
      induction S using Finset.induction_on with
      | empty=>simp
      | @insert p S hp ih=>rw [Finset.prod_insert hp,Finset.prod_insert hp,ih,Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _=>by positivity)]
    rw [he]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm

  have heq:(n.divisors.card:ℝ)=(∏p∈n.primeFactors,f p)*(n:ℝ)^(ε/2):=by
    rw [← hpow,← Finset.prod_mul_distrib,Nat.card_divisors hn.ne',Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0:0<(p:ℝ):=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    dsimp [f]
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (pow_pos hp0 _) _).ne']
    norm_num
  rw [heq]
  calc
    _ ≤ (C*(n:ℝ)^(ε/2))*(n:ℝ)^(ε/2):=mul_le_mul_of_nonneg_right hh (by positivity)
    _ = C*(n:ℝ)^ε:=by rw [mul_assoc,← Real.rpow_add (by exact_mod_cast hn),show ε/2+ε/2=ε by ring]

end
end GouDivisorBound
