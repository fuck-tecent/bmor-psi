import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanFiniteSieveBudget.Arithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanFiniteSieveBudget.Dual
open Real Finset ArithmeticFunction GoldbachDensityCircle FiniteRamanujan
set_option maxHeartbeats 650000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanFiniteSieveBudget : (by
  classical
  exact
    let c := fun (q N : ℕ) =>
      ∑ d ∈ q.divisors.filter (fun d => d ∣ N),
        (d : ℝ)*(ArithmeticFunction.moebius (q/d) : ℝ)
    let a := fun (q N : ℕ) =>
      if Squarefree q then c q N/(q.totient : ℝ)^2 else (0 : ℝ)
    ∀ (X Q T : ℕ), 0 < X →
      (∑ N ∈ Finset.Icc X (2*X), (∑ q ∈ Finset.Ioc Q T, a q N)^2)/(X : ℝ) ≤
        ((Real.pi*((X : ℝ)+1)+(T : ℝ)^2)/(X : ℝ))*
          (∑ q ∈ Finset.Ioc Q T, if Squarefree q then (1 : ℝ)/(q.totient : ℝ)^3 else 0)) := by
  classical
  intro c a X Q T hX
  let I := fun q:ℕ=>(range q).filter (fun b=>b.Coprime q)
  let E := fun (n q b:ℕ)=>Complex.exp (((2*π*(-(n:ℝ)*(b:ℝ)/(q:ℝ)):ℝ):ℂ)*Complex.I)
  let w := fun (q:ℕ) (_:ℕ)=> if Q<q then (amp q)^2 else 0
  have hI : (Icc 1 T).filter (fun q=>Q<q) = Ioc Q T := by
    ext q;simp only [mem_filter,mem_Icc,mem_Ioc];omega
  have hE (n q b:ℕ) : E n q b=fourier (-(n:ℤ)) (arcCenter (q,b):AddCircle (1:ℝ)) := by
    rw [fourier_coe_apply,arcCenter];dsimp only [E];push_cast;congr 1;ring
  have hv (n:ℕ) : (∑ q ∈ Icc 1 T,∑ b ∈ I q,w q b*E n q b)=(∑ q ∈ Ioc Q T,a q n:ℝ) := by
    rw [Complex.ofReal_sum,←hI,sum_filter]
    apply sum_congr rfl;intro q _
    by_cases hq:Q<q
    · simp only [w,if_pos hq,←mul_sum]
      rw [mul_comm];simp_rw [hE]
      exact arith n q
    · simp [w,hq]
  have hw : (∑ q ∈ Icc 1 T,∑ b ∈ I q,‖w q b‖^2) =
      ∑ q ∈ Ioc Q T, if Squarefree q then (1:ℝ)/(q.totient:ℝ)^3 else 0 := by
    rw [←hI,sum_filter]
    apply sum_congr rfl;intro q hq
    have hq' : 0<q := (mem_Icc.mp hq).1
    have ht : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq'
    have hic : (I q).card=q.totient := by simp only [I,Nat.totient_eq_card_coprime];congr 1;ext b;simp [Nat.coprime_comm]
    by_cases hl:Q<q
    · by_cases hs:Squarefree q
      · have hμ : (moebius q:ℂ)^2=1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hs
        simp only [w,if_pos hl,if_pos hs,amp,div_pow,hμ,sum_const,nsmul_eq_mul,hic,norm_div,norm_one,norm_pow,Complex.norm_natCast]
        field_simp
      · simp [w,hl,hs,amp,moebius_eq_zero_of_not_squarefree hs]
    · simp [w,hl]
  have hb := FiniteRamanujan.dual X (X+1) T w
  change (∑ n ∈ Ico X (X+(X+1)),‖∑ q ∈ Icc 1 T,∑ b ∈ I q,w q b*E n q b‖^2) ≤
    (π*((X+1:ℕ):ℝ)+(T:ℝ)^2)*(∑ q ∈ Icc 1 T,∑ b ∈ I q,‖w q b‖^2) at hb
  have hxset : Ico X (X+(X+1))=Icc X (2*X) := by ext k;simp only [mem_Ico,mem_Icc];omega
  simp only [hv,Complex.norm_real,Real.norm_eq_abs,sq_abs,hxset,hw,Nat.cast_add,Nat.cast_one] at hb
  apply (div_le_div_of_nonneg_right hb (Nat.cast_nonneg X)).trans_eq
  ring