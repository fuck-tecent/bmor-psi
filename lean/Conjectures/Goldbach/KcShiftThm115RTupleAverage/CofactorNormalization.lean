import Conjectures.Goldbach.KcShiftThm115RTupleAverage.MarkedMultipliers
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.WeightedCofactors

open Finset Filter KcShiftTII KcShiftSharp KcShiftP71 KcShiftP71.TypeI

namespace KcShiftTuple

theorem mark_family_at_scale (k : ℕ) {B B₀ θ : ℝ} (hB : 2 ≤ B) (hB₀ : 2*max 0 B₀ ≤ B)
    (hθ : 0 < θ) :
    ∃ S : ℝ, 0 < S ∧ ∀ᶠ Q : ℝ in atTop,
      let x := cofactorScale k B Q
      let lam := markLambda B Q
      Family x k lam B₀ θ ∧ 0 ≤ Sbound k lam ∧ Sbound k lam ≤ S*Real.log (Real.log Q) := by
  let t := (7:ℝ)^(k-1)*B
  have ht : 0 < t := by exact mul_pos (by positivity) (by linarith)
  let s := ∑ i ∈ Icc 1 k, (7:ℝ)^(i-1)*B
  have hs : 0 ≤ s := sum_nonneg fun i _ => mul_nonneg (by positivity) (by linarith)
  have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨s/Real.log 2+3, by positivity,?_⟩
  filter_upwards [cofactor_geometry k (by linarith : 0 ≤ B) (by norm_num : (0:ℝ)<1) 0,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
    Real.tendsto_log_atTop.eventually ((isLittleO_log_rpow_atTop hθ).bound (inv_pos.mpr ht)),
    eventually_ge_atTop (2:ℝ)] with Q hg hL hlittle hQ
  intro x lam
  let L := Real.log Q
  have hQ0 : 0 < Q := by linarith
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hll : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).mpr hL
  obtain ⟨hx,hx',_,_,_⟩ := hg
  change Q ≤ x at hx
  change x ≤ Q^(11/10:ℝ) at hx'
  have hX := Real.log_le_log hQ0 hx
  have hX' := Real.log_le_log (hQ0.trans_le hx) hx'
  rw [Real.log_rpow hQ0] at hX'
  have hxx := Real.log_le_log (hL0.trans_le hX) hX'
  rw [Real.log_mul (by norm_num) hL0.ne'] at hxx
  have hu : Real.log (Real.log x) ≤ 2*Real.log L := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<11/10)]
  have hB' := mul_le_mul_of_nonneg_right hB₀ (by linarith : 0 ≤ Real.log L)
  have had : KcShiftTII.F.Adm k lam := by
    constructor
    · simpa [lam,markLambda] using mul_pos (by linarith : 0 < B) (by linarith : 0 < Real.log L)
    · intro i hi _
      have he : (7:ℝ)^i = 7^(i-1)*7 := by rw [←pow_succ]; congr 1; omega
      simp only [lam,markLambda,Nat.add_sub_cancel,he]; ring_nf; rfl
  have hsum : Sbound k lam = s*Real.log L/Real.log 2+3 := by
    simp only [Sbound,lam,markLambda,s, L, sum_mul]
  refine ⟨⟨?_,?_,had.2⟩,?_,?_⟩
  · have hllx : 0 ≤ Real.log (Real.log x) :=
      (show 0 ≤ Real.log L by linarith).trans (Real.log_le_log hL0 hX)
    calc B₀*Real.log (Real.log x) ≤ (max 0 B₀)*Real.log (Real.log x) :=
           mul_le_mul_of_nonneg_right (le_max_right _ _) hllx
         _ ≤ (max 0 B₀)*(2*Real.log L) := mul_le_mul_of_nonneg_left hu (le_max_left _ _)
         _ ≤ lam 1 := by simpa [lam,markLambda,L,mul_assoc,mul_left_comm,mul_comm] using hB'
  · change t*Real.log L ≤ (Real.log x)^θ
    change ‖Real.log L‖ ≤ t⁻¹*‖L^θ‖ at hlittle
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith),Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hL0.le θ)] at hlittle
    calc _ ≤ t*(t⁻¹*L^θ) := mul_le_mul_of_nonneg_left hlittle ht.le
         _ = L^θ := by rw [←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
         _ ≤ _ := Real.rpow_le_rpow hL0.le hX hθ.le
  · rw [hsum]
    exact add_nonneg (div_nonneg (mul_nonneg hs (by linarith)) hl2.le) (by norm_num)
  · rw [hsum]; change _ ≤ (s/Real.log 2+3)*Real.log L
    rw [add_mul,div_mul_eq_mul_div]; linarith

theorem cofactor_normalization (k : ℕ) {B : ℝ} (hB : 2 ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Q : ℝ in atTop,
      cofactorScale k B Q ≤ A*((multiplierSet k B Q).card:ℝ)*
        (((Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime).card:ℝ)*Real.log Q*(Real.log (Real.log Q))^k := by
  obtain ⟨C,hC,hcard⟩ := multiplier_family_card k hB
  refine ⟨16*4^k*C,by positivity,?_⟩
  filter_upwards [hcard,prime_interval_lower,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with Q hd hq hQ hL
  have hll := Real.log_nonneg hL
  have hu := mul_le_mul hd hq (zero_le_one.trans hQ) (by positivity :
    0 ≤ C*(Real.log (Real.log Q))^k*((multiplierSet k B Q).card:ℝ))
  have hv := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*(4:ℝ)^k)
  unfold cofactorScale multiplierHeight
  convert hv using 1 <;> ring


/-- Lemma 15.1 for the multiplier and cofactor intervals of Theorem 1.15. -/
theorem weighted_dyadic {k : ℕ} {θ ζ ι ϱ C E B β : ℝ} (hp : ParamHypS θ ζ ι ϱ (1/11) C E ζ k)
    (hB : 2 ≤ B) (hB₀ : 2*max 0 (B0parS (1/11) C E ζ ζ ι ϱ k) ≤ B)
    (hβ : 2-C-E/2 < β) (hβ' : β ≤ 0) {N : ℤ} (hN : N ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Q : ℝ in atTop,
      let x := cofactorScale k B Q
      let D := multiplierSet k B Q
      let S := (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime
      let z := Real.exp ((Real.log x)^ζ)
      let U := x^(1/10:ℝ)
      let v := fun a q : ℕ => ((a:ℤ)*q+N).toNat
      ∀ (u c : ℕ → ℂ) (M : ℝ), 0 ≤ M → (∀ a ∈ D, ‖u a‖ ≤ 1) → (∀ q ∈ S, ‖c q‖ ≤ M) →
      ‖∑ q ∈ S, ∑ a ∈ D, u a*c q*((primeLog (v a q) - Phi z U U (v a q):ℝ):ℂ)‖ ≤
        A*x*(Real.log Q)^β*Real.sqrt ((∑ q ∈ S, ‖c q‖^2)/Q) + A*x^(2/3:ℝ)*M := by
  classical
  obtain ⟨A,hA,hw⟩ := weighted_cofactors hp hN
  obtain ⟨T,hT,hm⟩ := mark_family_at_scale k hB hB₀ hp.1
  have hg := cofactor_geometry k (by linarith : 0 ≤ B) hp.2.2.2.1 N
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hw
  let d := 2-C-E/2
  have hd : 0 < β-d := sub_pos.mpr hβ
  refine ⟨max (A*T) A,lt_of_lt_of_le hA (le_max_right _ _),?_⟩
  filter_upwards [hg,hm,multiplier_mass k hB N,multiplier_height_bounds k (by linarith : 0 ≤ B),
    eventually_ge_atTop (max 2 x₀),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    Real.tendsto_log_atTop.eventually ((isLittleO_log_rpow_atTop hd).bound zero_lt_one)] with Q hg hm hv hH hQ hL hs
  intro x D S z U v u c M hM hu hc
  obtain ⟨hx,_,_,hcard,hgeo⟩ := hg
  have hQ2 : 2 ≤ Q := (le_max_left _ _).trans hQ
  have hQ0 : 0 < Q := by linarith
  have hL0 : 0 < Real.log Q := by linarith
  have hx0 : 0 < x := hQ0.trans_le hx
  have hcap : multiplierHeight k B Q ≤ 5*x := by
    dsimp only [x,cofactorScale]
    nlinarith [mul_le_mul_of_nonneg_left hQ2 (zero_le_one.trans hH.1)]
  obtain ⟨hV,hV'⟩ := hv x hcap
  obtain ⟨hf,hS,hS'⟩ := hm
  have hq {q : ℕ} (hq : q ∈ S) : Q < (q:ℝ) ∧ (q:ℝ) ≤ 2*Q :=
    ⟨(Nat.floor_lt hQ0.le).mp (mem_Ioc.mp (mem_filter.mp hq).1).1,
    (Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hq).1).2⟩
  have h := hx₀ x (((le_max_right _ _).trans hQ).trans hx) (markLambda B Q) D S u c Q M hQ0 hM
    hf hS hV hV' (fun _ ha => multiplier_marked hB hL hcap N ha)
    (fun a ha => ⟨(multiplier_height_mem ha hL0).1, hu a ha⟩)
    (fun q hqs => ⟨(hq hqs).1,hc q hqs⟩) hcard
    (fun a ha q hqs => hgeo a ha q (hq hqs).1 (hq hqs).2)
  have hs' : Real.log (Real.log Q) ≤ (Real.log Q)^(β-d) := by
    simpa [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ Real.log Q)),
      abs_of_nonneg (Real.rpow_nonneg hL0.le (β-d))] using hs
  have hd' : (Real.log x)^d ≤ (Real.log Q)^d :=
    Real.rpow_le_rpow_of_nonpos hL0 (Real.log_le_log hQ0 hx) (hβ.le.trans hβ')
  have hh := mul_le_mul (hS'.trans (mul_le_mul_of_nonneg_left hs' hT.le)) hd'
    (Real.rpow_nonneg (hL0.trans_le (Real.log_le_log hQ0 hx)).le d)
    (mul_nonneg hT.le (Real.rpow_nonneg hL0.le _))
  rw [mul_assoc,←Real.rpow_add hL0,sub_add_cancel] at hh
  apply h.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc A*Sbound k (markLambda B Q)*x*(Real.log x)^d =
           A*x*(Sbound k (markLambda B Q)*(Real.log x)^d) := by ring
         _ ≤ A*x*(T*(Real.log Q)^β) := mul_le_mul_of_nonneg_left hh (mul_nonneg hA.le hx0.le)
         _ = (A*T)*x*(Real.log Q)^β := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right
           (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le) (Real.rpow_nonneg hL0.le _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg hx0.le _)) hM


set_option maxHeartbeats 1600000 in
/-- Logarithmic and cofactor-scale comparisons for a single coordinate in
the telescoping sum. -/
theorem column_rates (n k : ℕ) {β γ κ : ℝ} (hgap : β+(n+1:ℕ)/2 < -γ)
    (hκ : 2*((n:ℝ)+γ+2) ≤ κ) (A H G J F : ℝ)
    (hA : 0 < A) (hH : 0 < H) (hG : 0 < G) (hJ : 0 < J) (hF : 0 < F) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Q : ℝ in atTop,
    let L := Real.log Q
    let l := Real.log L
    let M := (G*l)^n*(2*L)^n
    let V := J*(G*l)^(2*n)*(L^n/L)*l
    ∀ x d s : ℝ, Q ≤ x → 0 ≤ d → 0 < s → x ≤ H*d*s*L*l^k →
      (A*x*L^β*Real.sqrt V+A*x^(2/3:ℝ)*M)/s +
        M*Real.sqrt (F*d^2*L^(2-κ)) ≤ K*d*L^(-γ) := by
  let g := -γ-β-((n:ℝ)+1)/2
  have hg : 0 < g := by dsimp [g]; push_cast at hgap; linarith
  let j := (n:ℝ)+k+3
  have hj : 0 < j := by dsimp [j]; positivity
  let η := min 1 g / j
  have hη : 0 < η := div_pos (lt_min zero_lt_one hg) hj
  have heq : η*j=min 1 g := div_mul_cancel₀ _ hj.ne'
  have he₁ : η*((n:ℝ)+1) ≤ 1 := by
    apply le_trans _ (min_le_left 1 g); rw [←heq]
    apply mul_le_mul_of_nonneg_left _ hη.le; dsimp [j]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have heg : η*((n:ℝ)+1+k) ≤ g := by
    apply le_trans _ (min_le_right 1 g); rw [←heq]
    apply mul_le_mul_of_nonneg_left _ hη.le; dsimp [j]; linarith
  let m := G^n*2^n
  let v := Real.sqrt J*G^n
  let b := -γ-1-η*k
  have hm : 0 < m := by dsimp [m]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  let K := A*(v+m)*H+m*Real.sqrt F
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have hlog := (isLittleO_log_rpow_atTop hη).bound zero_lt_one
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((n:ℝ)+1-b) (by norm_num : (0:ℝ)<1/3)).bound zero_lt_one
  filter_upwards [Real.tendsto_log_atTop.eventually hlog,hsmall,eventually_ge_atTop (2:ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with Q hlog hsmall hQ hl hL
  intro L l M V x d s hx hd hs hxs
  have hLp := zero_lt_one.trans_le hL
  have hlp := zero_lt_one.trans_le hl
  have hx0 : 0 < x := by linarith
  have hll : 1 ≤ l := hl
  have hLP : 0 < L := hLp
  have hlpow : l ≤ L^η := by
    change ‖l‖ ≤ 1*‖L^η‖ at hlog
    simpa only [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hll),abs_of_pos (Real.rpow_pos_of_pos hLP η),one_mul] using hlog
  have hp (t : ℝ) (a : ℕ) : (L^t)^a = L^(t*a) := by rw [Real.rpow_mul hLp.le,Real.rpow_natCast]
  have hn (a : ℕ) : L^a = L^(a:ℝ) := (Real.rpow_natCast L a).symm
  have hlg (a : ℕ) : l^a ≤ L^(η*a) := (pow_le_pow_left₀ hlp.le hlpow a).trans_eq (hp _ _)
  have hM : M ≤ m*L^((n:ℝ)+1) := by
    dsimp [M,m]; rw [mul_pow,mul_pow]
    calc G^n*l^n*(2^n*L^n) ≤ G^n*L^(η*n)*(2^n*L^(n:ℝ)) := by rw [←hn]; gcongr; exact hlg n
         _ = G^n*2^n*L^((n:ℝ)+η*n) := by rw [Real.rpow_add hLp]; ring
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           apply Real.rpow_le_rpow_of_exponent_le hL; linarith
  let α := ((n:ℝ)-1)/2+η*(n+1)
  have hLratio : (L^(((n:ℝ)-1)/2))^2=L^n/L := by
    rw [hp,show (((n:ℝ)-1)/2)*(2:ℕ)=(n:ℝ)-1 by push_cast; ring,Real.rpow_sub hLp,Real.rpow_one,Real.rpow_natCast]
  have hsqrt : Real.sqrt V ≤ v*L^α := by
    let l' := Real.sqrt l
    have hsl : l' ≤ l := (Real.sqrt_le_sqrt (show l ≤ l^2 by nlinarith [mul_nonneg (zero_le_one.trans hll) (sub_nonneg.mpr hll)])).trans_eq (Real.sqrt_sq (zero_le_one.trans hll))
    have hex : V = (Real.sqrt J*(G*l)^n*L^(((n:ℝ)-1)/2)*l')^2 := by
      change J*(G*l)^(2*n)*(L^n/L)*l = _
      rw [mul_pow _ l' 2,mul_pow _ (L^(((n:ℝ)-1)/2)) 2,mul_pow (Real.sqrt J) ((G*l)^n) 2,Real.sq_sqrt hJ.le,show l'^2=l from Real.sq_sqrt (zero_le_one.trans hll),hLratio,←pow_mul,show n*2=2*n by omega]
    have h0 : 0 ≤ Real.sqrt J*(G*l)^n*L^(((n:ℝ)-1)/2)*l' := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (mul_nonneg hG.le (zero_le_one.trans hll)) _)) (Real.rpow_nonneg hLP.le _)) (Real.sqrt_nonneg _)
    rw [hex,Real.sqrt_sq h0,mul_pow]
    have ha : L^α=L^(η*n)*L^(((n:ℝ)-1)/2)*L^η := by
      rw [←Real.rpow_add hLp,←Real.rpow_add hLp]; congr 1; dsimp [α]; ring
    rw [ha]; dsimp [v]
    calc _ ≤ Real.sqrt J*(G^n*L^(η*n))*L^(((n:ℝ)-1)/2)*L^η := by gcongr <;> first | exact hlg n | exact hsl.trans hlpow
         _ = _ := by ring
  have hxgrow : L^((n:ℝ)+1-b) ≤ x^(1/3:ℝ) := by
    apply le_trans _ (Real.rpow_le_rpow (by linarith : 0 ≤ Q) hx (by norm_num))
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hLp _),abs_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < Q) _),one_mul] using hsmall
  have hrate : L^β*Real.sqrt V ≤ v*L^b := by
    calc _ ≤ L^β*(v*L^α) := mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hLp.le _)
         _ = v*L^(β+α) := by rw [Real.rpow_add hLP β α]; ring
         _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ hv.le; apply Real.rpow_le_rpow_of_exponent_le hL; dsimp only [α,b]; dsimp only [g] at heg; linarith only [heg]
  have hsmallM : x^(2/3:ℝ)*M ≤ x*m*L^b := by
    have he : L^((n:ℝ)+1)=L^((n:ℝ)+1-b)*L^b := by rw [←Real.rpow_add hLp]; congr 1; ring
    have he' : x^(2/3:ℝ)*x^(1/3:ℝ)=x := by rw [←Real.rpow_add hx0]; norm_num
    rw [he] at hM
    calc _ ≤ x^(2/3:ℝ)*(m*(x^(1/3:ℝ)*L^b)) := by gcongr; exact hM.trans (by gcongr)
         _ = _ := by linear_combination m*L^b*he'
  have hnorm : x*L^b ≤ H*d*s*L^(-γ) := by
    have hbase : L*(L^(η*k))*L^b=L^(-γ) := by
      calc _ = L^((1:ℝ)+η*k+b) := by rw [Real.rpow_add hLP (1+η*k) b,Real.rpow_add hLP 1 (η*k),Real.rpow_one]
           _ = _ := by congr 1; dsimp [b]; ring
    calc _ ≤ (H*d*s*L*L^(η*k))*L^b := by gcongr; exact hxs.trans (by gcongr; exact hlg k)
         _ = (H*d*s)*(L*L^(η*k)*L^b) := by ring
         _ = _ := by rw [hbase]
  have hfirst : (A*x*L^β*Real.sqrt V+A*x^(2/3:ℝ)*M)/s ≤ A*(v+m)*H*d*L^(-γ) := by
    apply (div_le_iff₀ hs).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hrate (mul_nonneg hA.le hx0.le),
      mul_le_mul_of_nonneg_left hsmallM hA.le,mul_le_mul_of_nonneg_left hnorm (mul_nonneg hA.le (add_nonneg hv.le hm.le))]
  have hmoment : Real.sqrt (F*d^2*L^(2-κ))=Real.sqrt F*d*L^(1-κ/2) := by
    rw [show L^(2-κ)=(L^(1-κ/2))^2 by rw [hp]; congr 1; push_cast; ring,Real.sqrt_mul (by positivity),
      Real.sqrt_mul hF.le,Real.sqrt_sq hd,Real.sqrt_sq (Real.rpow_nonneg hLp.le _)]
  rw [hmoment]
  have hsecond : M*(Real.sqrt F*d*L^(1-κ/2)) ≤ m*Real.sqrt F*d*L^(-γ) := by
    calc _ ≤ (m*L^((n:ℝ)+1))*(Real.sqrt F*d*L^(1-κ/2)) := mul_le_mul_of_nonneg_right hM (by positivity)
         _ = m*Real.sqrt F*d*L^((n:ℝ)+1+(1-κ/2)) := by rw [Real.rpow_add hLP ((n:ℝ)+1) (1-κ/2)]; ring
         _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ (by positivity); apply Real.rpow_le_rpow_of_exponent_le hL; linarith
  exact (add_le_add hfirst hsecond).trans_eq (by dsimp [K]; ring)

end KcShiftTuple
