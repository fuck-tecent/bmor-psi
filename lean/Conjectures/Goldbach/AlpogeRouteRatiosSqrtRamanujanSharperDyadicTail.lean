import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSharperDyadicTail.High
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSharperDyadicTail.Norm
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSharperDyadicTail.Totient
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanHalfPowerMajorant
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanColumnSquareBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSeriesEulerProduct
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanFiniteSieveBudget
open Real Finset SharpRamanujan
set_option maxHeartbeats 700000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSharperDyadicTail : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let c := fun (q N : ℕ) =>
      ∑ d ∈ q.divisors.filter (fun d => d ∣ N),
        (d : ℝ)*(ArithmeticFunction.moebius (q/d) : ℝ)
    let a := fun (q N : ℕ) =>
      if Squarefree q then c q N/(q.totient : ℝ)^2 else (0 : ℝ)
    ∀ ε : ℝ, 0 < ε → ε < 1/4 →
      ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 0 < X → 0 < Q → Q^2 ≤ X →
        Real.sqrt ((∑ N ∈ (Finset.Icc X (2*X)).filter (fun N => Even N),
          (SS N-(∑ q ∈ Finset.Icc 1 Q, a q N))^2)/(X : ℝ)) ≤
            C*((Q : ℝ)^(-1+ε)+(X : ℝ)^(-1/4+ε))) := by
  classical
  intro C0 SS c a ε he he'
  obtain ⟨D,hD,high⟩ := RamanujanHigh.assemble Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanHalfPowerMajorant
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanColumnSquareBudget Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSeriesEulerProduct
    (2*ε) (by linarith) (by linarith)
  obtain ⟨A,hA,hφ⟩ := finite_tail ε he he'
  let K := 2*π+1
  have hK : 0<K := by dsimp only [K];positivity
  let B := sqrt (K*A)
  refine ⟨B+2*D,by dsimp only [B];positivity,?_⟩
  intro X Q hX hQ hQX
  let T := ⌊sqrt (X:ℝ)⌋₊
  have hx : (0:ℝ)<X := by exact_mod_cast hX
  have hq : (0:ℝ)<Q := by exact_mod_cast hQ
  have hQT : Q≤T := Nat.le_floor (le_sqrt_of_sq_le (by exact_mod_cast hQX))
  have hTX : (T:ℝ)^2≤X := by
    have h1 := Nat.floor_le (sqrt_nonneg (X:ℝ))
    exact (pow_le_pow_left₀ (Nat.cast_nonneg T) h1 2).trans_eq (sq_sqrt hx.le)
  let S := (Icc X (2*X)).filter Even
  let f := fun n:ℕ=>SS n-∑ q ∈ Icc 1 T,a q n
  let g := fun n:ℕ=>∑ q ∈ Ioc Q T,a q n
  let R := (Q:ℝ)^(-1+ε)
  let U := (X:ℝ)^(-1/4+ε)
  have hR : 0≤R := rpow_nonneg hq.le _
  have hU : 0≤U := rpow_nonneg hx.le _
  have hF : rms X S f≤(2*D)*U := calc
    _ ≤ D*(T:ℝ)^(-(1/2-2*ε)) := high X T hX (hQ.trans_le hQT)
    _ ≤ D*(2*U) := mul_le_mul_of_nonneg_left (floor_power hX he he') hD.le
    _ = _ := by ring
  have hfin := Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanFiniteSieveBudget X Q T hX
  let m := ∑ q ∈ Ioc Q T, if Squarefree q then (1:ℝ)/(q.totient:ℝ)^3 else 0
  change (∑ n ∈ Icc X (2*X),(g n)^2)/(X:ℝ) ≤ ((π*((X:ℝ)+1)+(T:ℝ)^2)/(X:ℝ))*m at hfin
  have hfactor : (π*((X:ℝ)+1)+(T:ℝ)^2)/(X:ℝ) ≤ K := by
    apply (div_le_iff₀ hx).mpr
    dsimp only [K]
    nlinarith only [hTX,mul_nonneg pi_pos.le (sub_nonneg.mpr (show (1:ℝ)≤X by exact_mod_cast hX))]
  have hM : 0 ≤ m := sum_nonneg fun q _=>by split_ifs <;> positivity
  have hG : rms X S g ≤ B*R := by
    apply sqrt_le_iff.mpr ⟨mul_nonneg (sqrt_nonneg _) hR,?_⟩
    have hsub := sum_le_sum_of_subset_of_nonneg (filter_subset Even (Icc X (2*X))) (fun n _ _=>sq_nonneg (g n))
    refine (div_le_div_of_nonneg_right hsub hx.le).trans (hfin.trans ?_)
    have hmul := mul_le_mul hfactor (hφ Q T hQ) hM hK.le
    apply hmul.trans_eq
    dsimp only [B,R]
    rw [mul_pow,sq_sqrt (by positivity),←rpow_mul_natCast hq.le,show (-1+ε)*(↑(2:ℕ):ℝ)= -2+2*ε by push_cast;ring]
    ring
  have split (n:ℕ) : SS n-∑ q ∈ Icc 1 Q,a q n = f n+g n := by
    have hu : (Icc 1 Q) ∪ (Ioc Q T)=Icc 1 T := by ext j;simp only [mem_union,mem_Icc,mem_Ioc];omega
    have hd : Disjoint (Icc 1 Q) (Ioc Q T) := disjoint_left.mpr (fun _ hl hr=>(mem_Ioc.mp hr).1.not_ge (mem_Icc.mp hl).2)
    dsimp only [f,g];rw [←hu,sum_union hd];ring
  simp_rw [split]
  change rms X S (fun n=>f n+g n)≤(B+2*D)*(R+U)
  apply (rms_add X S f g).trans ((add_le_add hF hG).trans ?_)
  have hB : 0≤B := sqrt_nonneg _
  nlinarith only [mul_nonneg hB hU,mul_nonneg hD.le hR]