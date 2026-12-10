import Conjectures.Goldbach.KcShiftThm115RTupleAverage.CofactorNormalization
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.PairCorrelation
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.Counting
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.DiagonalPhi
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SmallSieveAverage

open KcShiftTII KcShiftSharp Finset Filter KcShiftP71 KcShiftP71.TypeI

namespace KcShiftTuple

/-- Both prime-cofactor correlations on the frozen multiplier family. -/
theorem dyadic_pair_estimate (k : ℕ) {B ζ κ D : ℝ} (hB : 2 ≤ B) (hζ : 0 < ζ)
    (hζ' : ζ < 1) (hκ : 0 < κ) (hD : 0 < D) {N : ℤ} (hN : N ≠ 0) (hne : Even N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop,
    let x := cofactorScale k B Q
    let L := Real.log Q
    let z := Real.exp ((Real.log x)^ζ)
    let w := L^κ
    let U := x^(1/10:ℝ)
    let Ez := EzM z N.natAbs
    let S := primeInterval Q
    let v := fun t q : ℕ => ((t:ℤ)*q+N).toNat
    ∀ a ∈ multiplierSet k B Q, ∀ b ∈ multiplierSet k B Q, a ≠ b → ∀ full : Bool,
      let low := ∏ p ∈ primesTo w, (1-((roots N ![a,b] p).card:ℝ)/((p:ℝ)-1))
      let high := ∏ p ∈ primesTo z \ primesTo w,
        (1-((if full then roots N ![a,b] p else roots N ![a] p).card:ℝ)/((p:ℝ)-1))
      |(∑ q ∈ S, Phi z U U (v a q)*(if full then Phi z U U (v b q) else Rz w (v b q)))/S.card -
       (low*high)*(Ez*(if full then Ez else 1))| ≤ C*L^(-D) := by
  classical
  obtain ⟨b₀,hb₀,hm⟩ := multiplier_members (k:=k) hB N hN
  obtain ⟨C,hC,hpair⟩ := pair_correlation_at_cutoffs hζ hζ' hD hN hne
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp hpair
  refine ⟨C,hC,?_⟩
  filter_upwards [hm,dyadic_cutoffs k (by linarith : 0 ≤ B) hκ hζ hζ' hb₀ N,eventually_ge_atTop x₀]
    with Q hm hg hQx
  intro x L z w U Ez S v a ha b hb hab full low high
  obtain ⟨hQ,hQx',hY,hL,hlog,hlog',hw,hwz,hNw,hbig,hzQ,hS,hSY,hgeom⟩ := hg
  have hQ0 : 0 < Q := by linarith
  have h2Q : Q ≤ 2*Q := by linarith
  have hYlog : Real.log x/2 ≤ Real.log (2*Q) := by
    have := Real.log_le_log hQ0 h2Q; linarith
  have hzq (q : ℕ) (h : q ∈ Ioc ⌊Q⌋₊ ⌊2*Q⌋₊) : z < (q:ℝ) :=
    hzQ.trans_lt ((Nat.floor_lt hQ0.le).mp (mem_Ioc.mp h).1)
  obtain ⟨ha0,hale,hac⟩ := hm a ha
  obtain ⟨hb0,hble,hbc⟩ := hm b hb
  have hpow := Real.rpow_nonneg (show 0 ≤ L by linarith) b₀
  have haz : (a:ℝ) ≤ z := by linarith
  have hbz : (b:ℝ) ≤ z := by linarith
  have hmax : ((max N.natAbs ((b:ℤ)-a).natAbs:ℕ):ℝ) ≤ z := by
    rw [Nat.cast_max]; apply max_le (hNw.trans hwz)
    have h : ((b:ℤ)-a).natAbs ≤ b+a := by omega
    exact (by exact_mod_cast h : (((b:ℤ)-a).natAbs:ℝ) ≤ (b:ℝ)+a).trans (by linarith)
  have e := hx₀ x (hQx.trans hQx') (2*Q) w hY (by positivity) hYlog hw hwz hNw
    a b ⌊Q⌋₊ ⌊2*Q⌋₊ hab ha0 hb0 hac hbc haz hbz hmax (Nat.floor_mono h2Q)
    (Nat.floor_le (by positivity)) hzq hS hSY (fun q hq t ht => by
      rcases (mem_insert.mp ht) with rfl | hh
      · exact hgeom q hq t ha
      · have := mem_singleton.mp hh; subst t; exact hgeom q hq b hb) full
  exact e.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < L) hlog (neg_nonpos.mpr hD.le)) hC.le)


private noncomputable def lowPair (N : ℤ) (a b : ℕ) (w : ℝ) :=
  ∏ p ∈ primesTo w, (1-((roots N ![a,b] p).card:ℝ)/((p:ℝ)-1))

private noncomputable def bandRatio {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (w z : ℝ) :=
  (EzM z N.natAbs/smallNormalizer z)^r * (∏ p ∈ range (⌊z⌋₊+1), if ⌊w⌋₊ < p then tupleFactor N a p else 1)

private theorem lowPair_comm (N : ℤ) (a b : ℕ) (w : ℝ) : lowPair N a b w = lowPair N b a w := by
  unfold lowPair
  apply prod_congr rfl; intro p _
  have he : roots N ![a,b] p = roots N ![b,a] p := by
    ext u; simp only [roots,mem_filter,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]; rw [mul_comm ((a:ℤ)*u+N)]
  rw [he]

set_option maxHeartbeats 1600000 in
/-- Off-diagonal covariance of the actual Vaughan and small sieve weights,
averaged over the prime interval of the theorem. -/
theorem dyadic_off_diagonal (k : ℕ) {B ζ κ : ℝ} (hB : 2 ≤ B) (hζ : 0 < ζ)
    (hζ' : ζ < 1) (hκ : 0 < κ) {N : ℤ} (hN : N ≠ 0) (hne : Even N) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Q : ℝ in atTop,
    let x := cofactorScale k B Q
    let L := Real.log Q
    let z := Real.exp ((Real.log x)^ζ)
    let w := L^κ
    let U := x^(1/10:ℝ)
    let S := primeInterval Q
    let Δ := fun t q : ℕ => let v := ((t:ℤ)*q+N).toNat; Phi z U U v-smallNormalizer w*Rz w v
    ∀ a ∈ multiplierSet k B Q, ∀ b ∈ multiplierSet k B Q, a ≠ b →
      |∑ q ∈ S, 1/(S.card:ℝ)*Δ a q*Δ b q| ≤ K*L^(2-κ) := by
  classical
  obtain ⟨b₀,hb₀,hm⟩ := multiplier_members (k:=k) hB N hN
  obtain ⟨C,hC,hpair⟩ := dyadic_pair_estimate k hB hζ hζ' hκ hκ hN hne
  obtain ⟨A,hA,h₂⟩ := normalized_band 2 (by decide) hN (by norm_num : (0:ℝ) ≤ 1) hb₀ hκ
  obtain ⟨A',hA',h₁⟩ := normalized_band 1 (by decide) hN (by norm_num : (0:ℝ) ≤ 1) hb₀ hκ
  obtain ⟨B',hB',hprefix⟩ := rough_mean_prefix 2 hκ hκ
  obtain ⟨J,hJ,hU⟩ := small_normalizer_bound
  let V := J*κ
  let K := 4*(C+V*C+B')+3*V^2*(A+A')
  have hV : 0 < V := mul_pos hJ hκ
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  filter_upwards [hm,hpair,hprefix,Real.tendsto_log_atTop.eventually h₁,Real.tendsto_log_atTop.eventually h₂,
    dyadic_cutoffs k (by linarith : 0 ≤ B) hκ hζ hζ' hb₀ N] with Q hm hpair hprefix h₁ h₂ hg
  intro x L z w U S Δ a ha b hb hab
  obtain ⟨_,_,_,hL,_,_,hw,hwz,_,_,_,_,_,hv⟩ := hg
  let u := smallNormalizer w
  let E := EzM z N.natAbs
  let v := fun t q : ℕ => ((t:ℤ)*q+N).toNat
  let H := fun t q => Phi z U U (v t q)
  let R := fun t q => Rz w (v t q)
  let M := u^2*lowPair N a b w
  let ρ := fun _ : ℕ => 1/(S.card:ℝ)
  let mean := fun (f g : ℕ → ℝ) => (∑ q ∈ S, f q*g q)/(S.card:ℝ)
  let t := L^(-κ)
  have hLp := zero_lt_one.trans_le hL
  have ht : 0 ≤ t := Real.rpow_nonneg hLp.le _
  have hwp : 0 < w := by linarith
  have hu := hU w hw
  have hu' : u ≤ V*L := by
    rw [show Real.log w = κ*Real.log L from Real.log_rpow hLp κ] at hu
    dsimp [u,V]; nlinarith [Real.log_le_sub_one_of_pos hLp, mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos hLp) (mul_nonneg hJ.le hκ.le)]
  have hfactor (f g : ℕ → ℝ) : (∑ q ∈ S, ρ q*f q*g q) = mean f g := by
    dsimp [mean,ρ]; simp only [div_eq_inv_mul]; rw [mul_sum]
    apply sum_congr rfl; intro q _; ring
  have hsm (f g : ℕ → ℝ) (s : ℝ) : mean f (fun q => s*g q) = s*mean f g := by
    dsimp [mean]; rw [←mul_div_assoc,mul_sum]
    congr 1; apply sum_congr rfl; intro q _; ring
  have hr₁ (a b : ℕ) (ha : a ∈ multiplierSet k B Q) (hb : b ∈ multiplierSet k B Q) (hab : a ≠ b) :
      |mean (H a) (fun q => u*R b q)-(u^2*lowPair N a b w)*bandRatio N ![a] w z| ≤ u*(C*t) := by
    have hp := hpair a ha b hb hab false
    simp only [Bool.false_eq_true,↓reduceIte,mul_one] at hp
    have he := common_euler_main N ![a] hw hwz (lowPair N a b w)
    simp only [pow_one] at he
    rw [hsm]
    have he' : (u^2*lowPair N a b w)*bandRatio N ![a] w z =
        u*((lowPair N a b w*(∏ p ∈ primesTo z \ primesTo w, (1-((roots N ![a] p).card:ℝ)/((p:ℝ)-1))))*E) := by
      rw [he]; dsimp only [u,bandRatio]; ring
    rw [he',←mul_sub,abs_mul,abs_of_pos hu.1]
    exact mul_le_mul_of_nonneg_left hp hu.1.le
  have hp₂ := hpair a ha b hb hab true
  simp only [↓reduceIte] at hp₂
  have he₂ := common_euler_main N ![a,b] hw hwz (lowPair N a b w)
  have hhh : |mean (H a) (H b)-M*bandRatio N ![a,b] w z| ≤ C*t := by
    change |_ - (u^2*lowPair N a b w)*_| ≤ _
    rw [mul_comm (u^2),show lowPair N a b w*u^2*bandRatio N ![a,b] w z = _ from he₂.symm]
    simpa only [sq,mean,H,lowPair,v,t] using hp₂
  have hbb : |mean (fun q => u*R a q) (fun q => u*R b q)-M| ≤ B'*t := by
    have hc : ∀ i : Fin 2, ((![a,b] : Fin 2 → ℕ) i).Coprime N.natAbs := by
      intro i; fin_cases i <;> first | exact (hm a ha).2.2 | exact (hm b hb).2.2
    have hp := hprefix N ![a,b] hc
    change |roughTupleMean N ![a,b] Q w - ∏ p ∈ range (⌊w⌋₊+1), tupleFactor N ![a,b] p| ≤ B'*t at hp
    rw [rough_mean_product N ![a,b] Q w (by linarith) (by
      intro q hq i; fin_cases i
      · exact (hv q (mem_filter.mp hq).1 a ha).1
      · exact (hv q (mem_filter.mp hq).1 b hb).1),normalized_prefix] at hp
    simpa only [mean,M,lowPair,R,v,u,S,primeInterval,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using hp
  have hadd (m : ℕ) (b : Fin m → ℕ) (hb : ∀ i, b i ∈ multiplierSet k B Q) :
      ∀ i, 0 < b i ∧ b i ≤ ⌈1*L^b₀⌉₊ := by
    intro i
    refine ⟨(hm _ (hb i)).1,?_⟩
    rw [one_mul]
    exact_mod_cast ((hm _ (hb i)).2.1.trans (Nat.le_ceil _))

  have hpairIn : ∀ i, (![a,b] : Fin 2 → ℕ) i ∈ multiplierSet k B Q := by intro i; fin_cases i <;> assumption
  have hi : Function.Injective (![a,b] : Fin 2 → ℕ) := by
    intro i j he; fin_cases i <;> fin_cases j
    · rfl
    · exact (hab he).elim
    · exact (hab he.symm).elim
    · rfl
  have hratio := h₂ ![a,b] hi (hadd _ _ hpairIn) z hwz
  have hratio₁ (c : ℕ) (hc : c ∈ multiplierSet k B Q) : |bandRatio N ![c] w z-1| ≤ A'/w :=
    h₁ ![c] (fun i j _ => Subsingleton.elim i j) (hadd _ _ (by intro i; fin_cases i; exact hc)) z hwz
  have hM : |M| ≤ u^2 := by
    rw [show M=∏ p ∈ range (⌊w⌋₊+1), tupleFactor N ![a,b] p from (normalized_prefix 2 N ![a,b] w).symm]
    exact prefix_bound 2 N ![a,b] hw
  let ε := C*t+u*(C*t)+B'*t
  let δ := (A+A')/w
  have hε : C*t ≤ ε ∧ u*(C*t) ≤ ε ∧ B'*t ≤ ε := by
    have h₁ : 0 ≤ C*t := mul_nonneg hC.le ht
    have h₂ : 0 ≤ u*(C*t) := mul_nonneg hu.1.le h₁
    have h₃ : 0 ≤ B'*t := mul_nonneg hB'.le ht
    exact ⟨(le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃),
      (le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₃),le_add_of_nonneg_left (add_nonneg h₁ h₂)⟩
  have hδ : A/w ≤ δ ∧ A'/w ≤ δ := by dsimp [δ]; constructor <;> apply div_le_div_of_nonneg_right _ hwp.le <;> linarith
  have hbh : |mean (fun q => u*R a q) (H b)-M*bandRatio N ![b] w z| ≤ u*(C*t) := by
    have h := hr₁ b a hb ha hab.symm
    rw [lowPair_comm N b a] at h
    convert h using 3; dsimp [mean]; congr 1; apply sum_congr rfl; intro q _; ring
  have hc := covariance_from_correlations S ρ (H a) (H b) (fun q => u*R a q) (fun q => u*R b q)
    M (bandRatio N ![a,b] w z) (bandRatio N ![a] w z) (bandRatio N ![b] w z) ε δ
    (hratio.trans hδ.1) ((hratio₁ a ha).trans hδ.2) ((hratio₁ b hb).trans hδ.2)
    (by rw [hfactor]; exact hhh.trans hε.1) (by rw [hfactor]; exact (hr₁ a b ha hb hab).trans hε.2.1)
    (by rw [hfactor]; exact hbh.trans hε.2.1) (by rw [hfactor]; exact hbb.trans hε.2.2)
  apply hc.trans
  have he : L^(2-κ)=L^2*t := by rw [sub_eq_add_neg,Real.rpow_add hLp,Real.rpow_two]
  have hinv : 1/w=t := by rw [one_div]; exact (Real.rpow_neg hLp.le κ).symm
  have hll : L ≤ L^2 := by nlinarith [mul_nonneg hLp.le (sub_nonneg.mpr hL)]
  have hll' : 1 ≤ L^2 := hL.trans hll
  have hu₂ := pow_le_pow_left₀ hu.1.le hu' 2
  have hε' : ε ≤ (C+V*C+B')*(L^2*t) := by
    dsimp [ε]
    nlinarith [mul_le_mul_of_nonneg_right hu' (mul_nonneg hC.le ht),
      mul_le_mul_of_nonneg_right hll (mul_nonneg (mul_nonneg hV.le hC.le) ht),
      mul_le_mul_of_nonneg_right hll' (mul_nonneg (add_nonneg hC.le hB'.le) ht)]
  have hδ' : |M| *δ ≤ V^2*(A+A')*(L^2*t) := by
    dsimp [δ]; rw [div_eq_mul_inv,←one_div,hinv]
    nlinarith [mul_le_mul_of_nonneg_right (hM.trans hu₂) (mul_nonneg (add_nonneg hA.le hA'.le) ht)]
  rw [he]; dsimp [K]; linarith only [hε',hδ']


/-- Lemma 15.4 for signed multiplier weights, with the actual mean over
prime cofactors and the frozen multiplier set. -/
theorem dyadic_delta_moment {k : ℕ} (hk : 1 ≤ k) {B ζ κ : ℝ} (hB : 2 ≤ B)
    (hBd : 20+κ+(k:ℝ) ≤ B) (hζ : 0 < ζ) (hζ' : ζ < 1) (hκ : 0 < κ)
    {N : ℤ} (hN : N ≠ 0) (hne : Even N) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Q : ℝ in atTop,
    let x := cofactorScale k B Q
    let L := Real.log Q
    let z := Real.exp ((Real.log x)^ζ)
    let w := L^κ
    let U := x^(1/10:ℝ)
    let S := primeInterval Q
    let D := multiplierSet k B Q
    let Δ := fun t q : ℕ => let v := ((t:ℤ)*q+N).toNat; Phi z U U v-smallNormalizer w*Rz w v
    ∀ u : ℕ → ℝ, (∀ a ∈ D, |u a| ≤ 1) →
      ∑ q ∈ S, 1/(S.card:ℝ)*(∑ a ∈ D,u a*Δ a q)^2 ≤
        K*(D.card:ℝ)^2*L^(2-κ) := by
  obtain ⟨A,hA,hd⟩ := dyadic_delta_diagonal k hB hζ hζ' hκ hN
  obtain ⟨F,hF,hf⟩ := dyadic_off_diagonal k hB hζ hζ' hκ hN hne
  obtain ⟨C,hC,hcard⟩ := multiplier_power_card hk hB hBd
  refine ⟨A*C+F,by positivity,?_⟩
  filter_upwards [hd,hf,hcard,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with Q hd hf hc hL
  intro x L z w U S D Δ u hu
  have hL0 := zero_lt_one.trans_le hL
  let ℓ := L^(2-κ)
  have hℓ : 0 ≤ ℓ := Real.rpow_nonneg hL0.le _
  have h := tuple_pair_moment D S (fun _ => 1/(S.card:ℝ)) Δ (fun a => (u a:ℂ)) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu)
    (mul_nonneg hF.le hℓ) hd hf
  have norm (q : ℕ) : ‖∑ a ∈ D, (u a:ℂ)*(Δ a q:ℂ)‖^2 = (∑ a ∈ D,u a*Δ a q)^2 := by
    rw [show (∑ a ∈ D, (u a:ℂ)*(Δ a q:ℂ))=((∑ a ∈ D,u a*Δ a q:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [norm] at h
  have hle : L^20 ≤ (C*(D.card:ℝ))*ℓ := by
    have hlow : L^20 ≤ L^(20+κ)*ℓ := by
      rw [show ℓ=L^(2-κ) from rfl,←Real.rpow_add hL0,←Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hL; norm_num
    exact hlow.trans (mul_le_mul_of_nonneg_right hc hℓ)
  have hm := mul_le_mul_of_nonneg_left hle (mul_nonneg (Nat.cast_nonneg (α:=ℝ) D.card) hA.le)
  change _ ≤ (A*C+F)*(D.card:ℝ)^2*ℓ
  exact h.trans (by linarith only [hm])

/-- Cauchy's inequality for a bounded coordinate weight and an averaged
square bound on the remaining multiplier sum. -/
theorem bounded_prime_mean (S : Finset ℕ) (f c : ℕ → ℝ) {M T : ℝ} (hM : 0 ≤ M)
    (hS : 0 < S.card) (hc : ∀ q ∈ S, |c q| ≤ M)
    (hs : ∑ q ∈ S, 1/(S.card:ℝ)*(f q)^2 ≤ T) :
    |∑ q ∈ S, 1/(S.card:ℝ)*c q*f q| ≤ M*Real.sqrt T := by
  have hS' : (0:ℝ) < S.card := by exact_mod_cast hS
  have h₁ : 0 ≤ T := (sum_nonneg (fun _ _ => by positivity)).trans hs
  have hcs := sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun q => |f q|)
  simp only [sq_abs] at hcs
  have hden : (∑ q ∈ S, (f q)^2) ≤ S.card*T := by
    rw [←mul_sum,one_div,inv_mul_le_iff₀ hS'] at hs
    exact hs
  have hsum := hcs.trans (mul_le_mul_of_nonneg_left hden hS'.le)
  have hmean : (∑ q ∈ S, |f q|) ≤ S.card*Real.sqrt T := by
    nlinarith only [hsum,Real.sq_sqrt h₁,show 0 ≤ (S.card:ℝ)*Real.sqrt T by positivity,
      show (S.card*Real.sqrt T)^2=(S.card:ℝ)*(S.card*T) by rw [mul_pow,Real.sq_sqrt h₁]; ring]
  have hbound (q : ℕ) (hq : q ∈ S) : |1/(S.card:ℝ)*c q*f q| ≤ (M/S.card)*|f q| := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<1/S.card)]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hc q hq) (by positivity)).trans_eq (by ring)) (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbound).trans ?_)
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left hmean (div_nonneg hM hS'.le)).trans_eq (by field_simp)


set_option maxHeartbeats 1800000 in
/-- The two errors in each coordinate are controlled by the bilinear
cofactor estimate and the prime-cofactor second moment. -/
theorem tuple_average_at_parameters {n k : ℕ} (hk : 1 ≤ k)
    {θ ζ ι ϱ C E γ κ β B : ℝ} (hp : ParamHypS θ ζ ι ϱ (1/11) C E ζ k)
    (hB : 2 ≤ B) (hB₀ : 2*max 0 (B0parS (1/11) C E ζ ζ ι ϱ k) ≤ B)
    (hBd : 20+κ+(k:ℝ) ≤ B) (hβ : 2-C-E/2 < β) (hβ0 : β ≤ 0)
    (hgap : β+(n+1:ℕ)/2 < -γ) (hκ : 0 < κ) (hκ' : 2*((n:ℝ)+γ+2) ≤ κ)
    (hγκ : γ+(n+1:ℕ) ≤ κ) {N : ℤ} (hN : N ≠ 0) (hne : Even N) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ᶠ Q : ℝ in atTop,
      1/((multiplierSet k B Q).card:ℝ)^(n+1) *
        (∑ a ∈ tupleSet (n+1) k B Q, |weightedMean N a Q-∏' p, tupleFactor N a p|) ≤ Z*(Real.log Q)^(-γ) := by
  classical
  have hζ : 0 < ζ := hp.1.trans hp.2.2.1
  have hζ' := hp.2.2.2.1
  obtain ⟨A,hA,hw⟩ := weighted_dyadic hp hB hB₀ hβ hβ0 hN
  obtain ⟨H,hH,hxnorm⟩ := cofactor_normalization k hB
  obtain ⟨F,hF,hmo⟩ := dyadic_delta_moment hk hB hBd hζ hζ' hκ hN hne
  obtain ⟨b₀,hb₀,hmem⟩ := multiplier_members (k:=k) hB N hN
  obtain ⟨J,hJ,hcw⟩ := coordinate_second_moment n hN hb₀
  obtain ⟨V,hV,hU⟩ := small_normalizer_bound
  let G := V*κ+1
  have hG : 0 < G := by dsimp [G]; positivity
  obtain ⟨K,hK,hrate⟩ := column_rates n k hgap hκ' A H G J F hA hH hG hJ hF
  apply first_mean_from_columns n k hB hκ hγκ hN hK
  filter_upwards [hw,hxnorm,hmem,hcw,hmo,hrate,dyadic_cutoffs k (by linarith : 0 ≤ B) hκ hζ hζ' hb₀ N,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
    with Q hw hxnorm hm hcw hmo hrate hg hll
  intro D S L w v f g j b hb hi u hu
  let x := cofactorScale k B Q
  let z := Real.exp ((Real.log x)^ζ)
  let U := x^(1/10:ℝ)
  let h := fun a q => Phi z U U (v a q)
  let c := crossWeight j b f g
  let l := Real.log L
  let M := (G*l)^n*(2*L)^n
  obtain ⟨hQ,hQx,_,hL,_,hlog,hw₂,_,_,_,_,hS,_,hgeo⟩ := hg
  have hS0 : 0 < (S.card:ℝ) := by exact_mod_cast hS
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hl : 1 ≤ l := hll
  have hl0 := zero_lt_one.trans_le hl
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbm := Fintype.mem_piFinset.mp hb
  have hUw := hU w hw₂
  have hgBound : smallNormalizer w ≤ G*l := by
    rw [show Real.log w=κ*l from Real.log_rpow hL0 κ] at hUw
    dsimp [G]; linarith only [hUw.2,hl0]
  have hfg (i : Fin n) (q : ℕ) (hq : q ∈ S) :
      |g (b i) q| ≤ G*l ∧ |f (b i) q| ≤ 2*L ∧ (f (b i) q ≠ 0 → Nat.Prime (v (b i) q)) := by
    have hh := hgeo q (mem_filter.mp hq).1 (b i) (hbm i)
    have hv0 : 0 < v (b i) q := by dsimp [v]; have := hh.1; omega
    have hlogv : 0 ≤ Real.log (v (b i) q) := Real.log_nonneg (by exact_mod_cast hv0)
    have hlogx : Real.log (v (b i) q) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hv0) hh.2.2
    have r := Rz_eq_zero_or_one w (v (b i) q)
    constructor
    · change |smallNormalizer w*Rz w (v (b i) q)| ≤ _
      rcases r with hr|hr <;> rw [hr] <;> simp only [mul_zero,abs_zero,mul_one,abs_of_pos hUw.1]
      · positivity
      · exact hgBound
    · change |primeLog (v (b i) q)| ≤ _ ∧ (primeLog (v (b i) q) ≠ 0 → _)
      by_cases hpr : (v (b i) q).Prime
      · simpa [primeLog,hpr,abs_of_nonneg hlogv] using hlogx.trans hlog
      · simp [primeLog,hpr]; linarith
  obtain ⟨hsup,hmean⟩ := hcw j b hi (fun i => ⟨(hm _ (hbm i)).1,(hm _ (hbm i)).2.1⟩)
    f g (G*l) (by have hh : 1 ≤ G := le_add_of_nonneg_left (mul_nonneg hV.le hκ.le); nlinarith [mul_le_mul_of_nonneg_right hh hl0.le]) hfg
  let d := fun q => ∑ a ∈ D, u a*(h a q-g a q)
  have hsec := bounded_prime_mean S d c hM hS hsup (hmo u hu)
  have hbil := hw (fun a => (u a:ℂ)) (fun q => (c q:ℂ)) M hM
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hsup)
  let raw := ∑ q ∈ S, ∑ a ∈ D, u a*c q*(f a q-h a q)
  have hraw : |raw| ≤ A*x*L^β*Real.sqrt ((∑ q ∈ S, (c q)^2)/Q)+A*x^(2/3:ℝ)*M := by
    simpa only [raw,D,S,primeInterval,c,f,h,z,U,v,x,←Complex.ofReal_mul,←Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs,sq_abs] using hbil
  have hx0 : 0 ≤ x := (by linarith : 0 ≤ Q).trans hQx
  have hraw' := hraw.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmean)
    (mul_nonneg (mul_nonneg hA.le hx0) (Real.rpow_nonneg (show 0 ≤ L from hL0.le) β))) (le_refl _))
  have hcol : (∑ q ∈ S, 1/(S.card:ℝ)*c q*(∑ a ∈ D,u a*(f a q-g a q))) =
      raw/S.card+(∑ q ∈ S, 1/(S.card:ℝ)*c q*d q) := by
    rw [div_eq_inv_mul raw (S.card:ℝ)]
    dsimp only [raw,d]; rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl; intro q _
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro a _; ring
  rw [show crossWeight j b f g=c from rfl,hcol]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos hS0]
  exact (add_le_add (div_le_div_of_nonneg_right hraw' hS0.le) hsec).trans
    (hrate x D.card S.card hQx (Nat.cast_nonneg _) hS0 hxnorm)

end KcShiftTuple
