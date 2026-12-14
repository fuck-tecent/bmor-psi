import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevLift
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevBilinear
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevFactorCut

section
namespace KawadaWooley.QuarticKumchev
open Finset Comparison Bilinear
open scoped Classical
noncomputable section

/-- Uniform Type II norm on a dyadic block with arbitrary coefficients bounded
by one. This form supports lifting to factorizations and inserting rank cuts. -/
theorem bilinear_block_wide {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {M M' : ℕ} {P N α : ℝ} {q a : ℕ} (T : Finset ℕ) (lo hi : ℕ → ℕ),
      1024≤P → 0<M → M'≤2*M → (M:ℝ)≤P → 0<N → N≤M → 2*(M:ℝ)*N=P →
      P^(2/3:ℝ)≤4*(M:ℝ) → (M:ℝ)≤2*P^(11/12:ℝ) →
      0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P α a q → (∀ n ∈ T,N≤(n:ℝ) ∧ (n:ℝ)≤4*N) →
      bounded (Ioc M M') T (phase 4 α lo hi) (C*P^(23/24+ε)*(1+Real.log (2*P))) := by
  obtain ⟨K,hK,h⟩ := unbalanced_typeII_square_wide (show 0<2*ε by positivity)
  refine ⟨Real.sqrt K,Real.sqrt_pos.mpr hK,?_⟩
  intro M M' P N α q a T lo hi hp hm hM' hMP hN hNM hscale hMlo hMhi hα hq hc hQ he hH hT u v hu hv
  have hrow : (∑ m ∈ Ioc M M', ‖u m‖^2)≤M := by
    calc _ ≤ ∑ _ ∈ Ioc M M',(1:ℝ) := sum_le_sum fun m h => by
               simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hu m h) 2
         _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc];exact_mod_cast (by omega : M'-M≤M)
  have hpre := h T lo hi u v hp hm hM' hMP hN hNM hscale hMlo hMhi hα hq hc hQ he hH hT hv hrow
  have hbox : box (Ioc M M') T (phase 4 α lo hi) u v=bilinear 4 α M M' T lo hi u v := by
    unfold Comparison.box bilinear;simp_rw [mul_sum,mul_assoc]
  rw [hbox]
  have hp₀ : 0<P := by linarith
  have hlog : 0≤1+Real.log (2*P) := by linarith only [Real.log_nonneg (by linarith : 1≤2*P)]
  have hpow : P^(23/12+2*ε)=(P^(23/24+ε))^2 := by rw [←Real.rpow_mul_natCast hp₀.le];congr 1;push_cast;ring
  rw [hpow] at hpre
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simpa only [mul_pow,Real.sq_sqrt hK.le] using hpre

theorem bilinear_block {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {M M' : ℕ} {P N α : ℝ} {q a : ℕ} (T : Finset ℕ) (lo hi : ℕ → ℕ),
      1024≤P → 0<M → M'≤2*M → (M:ℝ)≤P → 0<N → N≤M → 2*(M:ℝ)*N=P →
      P^(2/3:ℝ)≤2*(M:ℝ) → (M:ℝ)≤2*P^(11/12:ℝ) →
      0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P α a q → (∀ n ∈ T,N≤(n:ℝ) ∧ (n:ℝ)≤4*N) →
      bounded (Ioc M M') T (phase 4 α lo hi) (C*P^(23/24+ε)*(1+Real.log (2*P))) := by
  obtain ⟨C,hC,h⟩ := bilinear_block_wide hε
  refine ⟨C,hC,?_⟩
  intro M M' P N α q a T lo hi hp hm hM' hMP hN hNM hsc hlo
  exact h T lo hi hp hm hM' hMP hN hNM hsc (by linarith only [hlo,Nat.cast_nonneg (α:=ℝ) M])

/-- There are at most τ(m) pairs of factors with product m. This allows
arbitrary row supports depending on both factors. -/
theorem factor_pair_card (S : Finset (ℕ×ℕ)) {m : ℕ} (hm : 0 < m) :
    (S.filter (fun t => t.1*t.2=m)).card ≤ m.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro t ht
    have h := (mem_filter.mp ht).2
    exact Nat.mem_divisors.mpr ⟨⟨t.2,h.symm⟩,hm.ne'⟩
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' he
    change i=i' at he
    subst i'
    have h := (mem_filter.mp hij).2
    have h' := (mem_filter.mp hij').2
    change i*j=m at h
    change i*j'=m at h'
    have hi : 0 < i := by
      by_contra! hh
      have : i=0 := by omega
      subst i
      simp_all
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hi (h.trans h'.symm))

/-- The intermediate-denominator contribution (3.45), on every grouped Type II
block. The larger factor is explicitly split as i*j, μ(d) is retained and
the condition L<dj≤U is exact. Three powers of a logarithm suffice up to the
usual divisor loss. -/
theorem medium_sieve_block {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {M M' L U s : ℕ} {P N α : ℝ} {q a : ℕ} (T : Finset ℕ)
      (S : Finset (ℕ×ℕ)) (u : ℕ → ℂ) (lo hi : ℕ → ℕ),
      1024≤P → 0<M → M'≤2*M → (M:ℝ)≤P → 0<N → N≤M → 2*(M:ℝ)*N=P →
      P^(2/3:ℝ)≤2*(M:ℝ) → (M:ℝ)≤2*P^(11/12:ℝ) →
      0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P α a q → (∀ n ∈ T,N≤(n:ℝ) ∧ (n:ℝ)≤4*N) →
      (∀ t ∈ S,t.1*t.2∈Ioc M M') → (∀ t ∈ S,‖u t.1‖≤1) → L≤U →
      ‖∑ t ∈ S,∑ d ∈ T.filter (fun d => d∣s),
        if L<d*t.2 ∧ d*t.2≤U then u t.1*(ArithmeticFunction.moebius d:ℂ)*phase 4 α lo hi (t.1*t.2) d else 0‖ ≤
        ((Nat.log 2 (max M' U)+2:ℕ):ℝ)^2*C*(2*P)^ε*P^(23/24+ε)*(1+Real.log (2*P)) := by
  obtain ⟨C,hC,hblock⟩ := bilinear_block hε
  obtain ⟨K,hK,htau⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow hε
  refine ⟨K*C,mul_pos hK hC,?_⟩
  intro M M' L U s P N α q a T S u lo hi hp hm hM' hMP hN hNM hsc hlow hhigh hα hq hc hQ he hH hT hS hu hLU
  let V := T.filter (fun d => d∣s)
  let F := phase 4 α lo hi
  let J := Nat.log 2 (max M' U)+1
  let Z := C*P^(23/24+ε)*(1+Real.log (2*P))
  let A := K*(2*P)^ε
  have hp₀ : 0<P := by linarith
  have hA : 0<A := mul_pos hK (Real.rpow_pos_of_pos (by positivity) _)
  have hb := hblock V lo hi hp hm hM' hMP hN hNM hsc hlow hhigh hα hq hc hQ he hH
    (fun n hn => hT n (mem_filter.mp hn).1)
  have hcard (m : ℕ) (h : m∈Ioc M M') : ((S.filter (fun t => t.1*t.2=m)).card:ℝ)≤A := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp h
    have h₀ := hm.trans hlo
    apply (Nat.cast_le.mpr (factor_pair_card S h₀)).trans ((htau m h₀).trans _)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by
      have hh := Nat.cast_le (α := ℝ).mpr (hhi.trans hM');push_cast at hh;linarith) hε.le) hK.le
  have hsingle (d : ℕ) (hd : d∈V) : ((V.filter (fun n => id n=d)).card:ℝ)≤1 := by
    exact_mod_cast (Finset.card_le_one_iff.mpr (fun h₁ h₂ => (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) : (V.filter (fun n => id n=d)).card≤1)
  have lifted := lift_fibres (fun t : ℕ×ℕ => t.1*t.2) id hA zero_lt_one hS (fun _ h => h) hcard hsingle hb
  have hmax : max M' U<2^J := Nat.lt_pow_succ_log_self (by decide) _
  have hj (t : ℕ×ℕ) (ht : t∈S) : t.2<2^J := by
    have hm' := mem_Ioc.mp (hS t ht)
    have hi : 0<t.1 := by
      by_contra! hh
      have h₁ : t.1=0 := by omega
      rw [h₁,zero_mul] at hm'
      omega
    exact ((Nat.le_mul_of_pos_left _ hi).trans (hm'.2.trans (le_max_left M' U))).trans_lt hmax
  have hl (d : ℕ) (_ : d∈V) : L/d<2^J := ((Nat.div_le_self ..).trans (hLU.trans (le_max_right ..))).trans_lt hmax
  have hh (d : ℕ) (_ : d∈V) : U/d<2^J := ((Nat.div_le_self ..).trans (le_max_right ..)).trans_lt hmax
  have hcpl := interval_mask lifted J Prod.snd (fun d => L/d) (fun d => U/d) hj hl hh
  have hv (d : ℕ) (_ : d∈V) : ‖(ArithmeticFunction.moebius d:ℂ)‖≤1 := by
    rw [Complex.norm_intCast,←Int.cast_abs];exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hg := hcpl (fun t => u t.1) (fun d => (ArithmeticFunction.moebius d:ℂ)) hu hv
  have heq : (∑ t ∈ S,∑ d ∈ V,if L<d*t.2 ∧ d*t.2≤U then u t.1*(ArithmeticFunction.moebius d:ℂ)*F (t.1*t.2) d else 0)=
      box S V (restrict (fun t d => L/d<t.2 ∧ t.2≤U/d) (fun t d => F (t.1*t.2) d))
        (fun t => u t.1) (fun d => (ArithmeticFunction.moebius d:ℂ)) := by
    apply sum_congr rfl
    intro t ht
    apply sum_congr rfl
    intro d hd
    have hd₀ : 0<d := by exact_mod_cast hN.trans_le (hT d (mem_filter.mp hd).1).1
    have hiff : L/d<t.2 ∧ t.2≤U/d ↔ L<d*t.2 ∧ d*t.2≤U := by
      rw [Nat.div_lt_iff_lt_mul hd₀,Nat.le_div_iff_mul_le hd₀,Nat.mul_comm t.2 d]
    by_cases hs : L<d*t.2 ∧ d*t.2≤U <;> simp [Comparison.restrict,hiff,hs]
  change ‖∑ t ∈ S,∑ d ∈ V,_‖≤_
  rw [heq]
  apply hg.trans_eq
  dsimp only [A,J];ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Comparison Bilinear
open scoped Classical
noncomputable section

abbrev triple := ℕ×ℕ×ℕ
def total (t : triple) := t.1*(t.2.1*t.2.2)

theorem factor_triple_card (S : Finset triple) {m : ℕ} (hm : 0 < m) :
    (S.filter (fun t => total t=m)).card ≤ m.divisors.card^2 := by
  rw [pow_two,←card_product]
  apply card_le_card_of_injOn (fun t : triple => (t.1,t.2.2))
  · rintro ⟨i,n,b⟩ ht
    have h := (mem_filter.mp ht).2
    change i*(n*b)=m at h
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨n*b,h.symm⟩,hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨⟨i*n,by rw [←h];ring⟩,hm.ne'⟩⟩
  · rintro ⟨i,n,b⟩ ht ⟨j,w,c⟩ ht' he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have h := (mem_filter.mp ht).2
    have h' := (mem_filter.mp ht').2
    change i*(n*b)=m at h
    change i*(w*b)=m at h'
    have hi : i≠0 := by rintro rfl;simp_all
    have hb : b≠0 := by rintro rfl;simp_all
    have h₁ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi) (h.trans h'.symm)
    exact Prod.ext rfl (Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hb) h₁) rfl)

private theorem tail_masks {S : Finset triple} {V : Finset ℕ} {F : triple → ℕ → ℂ} {E : ℝ}
    (hh : bounded S V F E) (l B L U : ℕ)
    (hp : ∀ t ∈ S,t.2.2.maxPrimeFac<2^l) (hv : ∀ v ∈ V,v.minFac<2^l)
    (hB : ∀ v ∈ V,B/v<2^l) (hL : ∀ v ∈ V,L/v<2^l) (hU : ∀ v ∈ V,U/v<2^l)
    (hw : ∀ t ∈ S,t.2.1*t.2.2<2^l) :
    bounded S V (restrict (fun t v => t.2.2.maxPrimeFac<v.minFac ∧ B/v<t.2.2.maxPrimeFac ∧
        L/v<t.2.1*t.2.2 ∧ t.2.1*t.2.2≤U/v) F) (((l+1:ℕ):ℝ)^4*E) := by
  have hp' (t : triple) (ht : t∈S) : t.2.2.maxPrimeFac<2^(l+1) := by have := hp t ht;rw [pow_succ];omega
  have hv' (v : ℕ) (ht : v∈V) : v.minFac<2^(l+1) := by have := hv v ht;rw [pow_succ];omega
  have h₁ := lt_mask hh (l+1) (fun t => t.2.2.maxPrimeFac) Nat.minFac hp' hv'
  have h₂ := gt_mask h₁ l (fun t => t.2.2.maxPrimeFac) (fun v => B/v) hp hB
  have h₃ := interval_mask h₂ l (fun t => t.2.1*t.2.2) (fun v => L/v) (fun v => U/v) hw hL hU
  have hnum : ((l+1:ℕ):ℝ)^2*(((l+1:ℕ):ℝ)*(((l+1:ℕ):ℝ)*E))=((l+1:ℕ):ℝ)^4*E := by ring
  rw [hnum] at h₃
  apply restrict_congr _ h₃
  intro t _ v _
  by_cases h₀ : t.2.2.maxPrimeFac<v.minFac <;> by_cases h₁ : B/v<t.2.2.maxPrimeFac <;>
    by_cases h₂ : L/v<t.2.1*t.2.2 ∧ t.2.1*t.2.2≤U/v <;> simp [Comparison.restrict,h₀,h₁,h₂]

/-- The large-divisor Type II block (3.46), with all four coupled inequalities
still present and all arithmetic coefficients, on an arbitrary support of row
triples (m,n,b) and column v. Here d=v*b is the canonical cut proved above. -/
theorem large_sieve_tail_block {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {M M' B L U s : ℕ} {P N α : ℝ} {q a : ℕ} (T : Finset ℕ)
      (S : Finset triple) (u : ℕ → ℂ) (lo hi : ℕ → ℕ),
      1024≤P → 0<M → M'≤2*M → (M:ℝ)≤P → 0<N → N≤M → 2*(M:ℝ)*N=P →
      P^(2/3:ℝ)≤2*(M:ℝ) → (M:ℝ)≤2*P^(11/12:ℝ) →
      0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P α a q → (∀ n ∈ T,N≤(n:ℝ) ∧ (n:ℝ)≤4*N) →
      (∀ t ∈ S,total t∈Ioc M M') → (∀ t ∈ S,‖u t.1‖≤1) → L≤U →
      ‖∑ t ∈ S,∑ v ∈ T.filter (fun v => v∣s),if t.2.2.maxPrimeFac<v.minFac ∧ B<v*t.2.2.maxPrimeFac ∧
          L<v*(t.2.1*t.2.2) ∧ v*(t.2.1*t.2.2)≤U then
          (u t.1*(ArithmeticFunction.moebius t.2.2:ℂ))*(ArithmeticFunction.moebius v:ℂ)*phase 4 α lo hi (total t) v else 0‖ ≤
        ((Nat.log 2 (4*M+U+B)+2:ℕ):ℝ)^4*C*(2*P)^(2*ε)*P^(23/24+ε)*(1+Real.log (2*P)) := by
  obtain ⟨C,hC,hblock⟩ := bilinear_block hε
  obtain ⟨K,hK,htau⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow hε
  refine ⟨K^2*C,by positivity,?_⟩
  intro M M' B L U s P N α q a T S u lo hi hp hm hM' hMP hN hNM hsc hlow hhigh hα hq hc hQ he hH hT hS hu hLU
  let V := T.filter (fun v => v∣s)
  let F := phase 4 α lo hi
  let J := Nat.log 2 (4*M+U+B)+1
  let A := K*(2*P)^ε
  have hp₀ : 0<P := by linarith
  have hA : 0<A := mul_pos hK (Real.rpow_pos_of_pos (by positivity) _)
  have hb := hblock V lo hi hp hm hM' hMP hN hNM hsc hlow hhigh hα hq hc hQ he hH
    (fun n hn => hT n (mem_filter.mp hn).1)
  have hcard (m : ℕ) (h : m∈Ioc M M') : ((S.filter (fun t => total t=m)).card:ℝ)≤A^2 := by
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp h
    have h₀ := hm.trans hlo
    have hk : (m.divisors.card:ℝ)≤A := (htau m h₀).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by
        have hh := Nat.cast_le (α := ℝ).mpr (hhi.trans hM');push_cast at hh;linarith) hε.le) hK.le)
    exact (show ((S.filter (fun t => total t=m)).card:ℝ)≤(m.divisors.card:ℝ)^2 by
      exact_mod_cast factor_triple_card S h₀).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2)
  have hsingle (v : ℕ) (_ : v∈V) : ((V.filter (fun n => id n=v)).card:ℝ)≤1 := by
    exact_mod_cast (Finset.card_le_one_iff.mpr (fun h₁ h₂ => (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) : (V.filter (fun n => id n=v)).card≤1)
  have lifted := lift_fibres total id (sq_pos_of_pos hA) zero_lt_one hS (fun _ h => h) hcard hsingle hb
  have hmax : 4*M+U+B<2^J := Nat.lt_pow_succ_log_self (by decide) _
  have hbase (t : triple) (ht : t∈S) : t.2.2≤t.2.1*t.2.2 ∧ t.2.1*t.2.2≤M' := by
    have hh := mem_Ioc.mp (hS t ht)
    change M<t.1*(t.2.1*t.2.2) ∧ t.1*(t.2.1*t.2.2)≤M' at hh
    have hi : 0<t.1 := by
      by_contra! hn
      have h₁ : t.1=0 := by omega
      rw [h₁,zero_mul] at hh
      omega
    have hn : 0<t.2.1 := by
      by_contra! hn
      have h₁ : t.2.1=0 := by omega
      rw [h₁,zero_mul,mul_zero] at hh
      omega
    exact ⟨Nat.le_mul_of_pos_left _ hn,(Nat.le_mul_of_pos_left _ hi).trans hh.2⟩
  have hVp (v : ℕ) (hv : v∈V) : 0<v := by exact_mod_cast hN.trans_le (hT v (mem_filter.mp hv).1).1
  have hV (v : ℕ) (hv : v∈V) : v≤4*M := by
    exact_mod_cast (hT v (mem_filter.mp hv).1).2.trans (mul_le_mul_of_nonneg_left hNM (by norm_num : (0:ℝ)≤4))
  have hmask := tail_masks lifted J B L U
    (fun t ht => (Nat.maxPrimeFac_le.trans ((hbase t ht).1.trans (hbase t ht).2)).trans_lt (by omega))
    (fun v hv => ((Nat.minFac_le (hVp v hv)).trans (hV v hv)).trans_lt (by omega))
    (fun v _ => (Nat.div_le_self ..).trans_lt (by omega)) (fun v _ => (Nat.div_le_self ..).trans_lt (by omega))
    (fun v _ => (Nat.div_le_self ..).trans_lt (by omega)) (fun t ht => (hbase t ht).2.trans_lt (by omega))
  have hμ (n : ℕ) : ‖(ArithmeticFunction.moebius n:ℂ)‖≤1 := by
    rw [Complex.norm_intCast,←Int.cast_abs];exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hg := hmask (fun t => u t.1*(ArithmeticFunction.moebius t.2.2:ℂ)) (fun v => (ArithmeticFunction.moebius v:ℂ))
    (fun t ht => by rw [norm_mul];exact mul_le_one₀ (hu t ht) (norm_nonneg _) (hμ _)) (fun v _ => hμ v)
  have heq : (∑ t ∈ S,∑ v ∈ V,if t.2.2.maxPrimeFac<v.minFac ∧ B<v*t.2.2.maxPrimeFac ∧
          L<v*(t.2.1*t.2.2) ∧ v*(t.2.1*t.2.2)≤U then
          (u t.1*(ArithmeticFunction.moebius t.2.2:ℂ))*(ArithmeticFunction.moebius v:ℂ)*F (total t) v else 0)=
      Comparison.box S V (restrict (fun t v => t.2.2.maxPrimeFac<v.minFac ∧ B/v<t.2.2.maxPrimeFac ∧
        L/v<t.2.1*t.2.2 ∧ t.2.1*t.2.2≤U/v) (fun t v => F (total t) v))
          (fun t => u t.1*(ArithmeticFunction.moebius t.2.2:ℂ)) (fun v => (ArithmeticFunction.moebius v:ℂ)) := by
    apply sum_congr rfl
    intro t ht
    apply sum_congr rfl
    intro v hv
    have hpv := hVp v hv
    have hcut : B/v<t.2.2.maxPrimeFac ↔ B<v*t.2.2.maxPrimeFac := by rw [Nat.div_lt_iff_lt_mul hpv,Nat.mul_comm]
    have hdiv : L/v<t.2.1*t.2.2 ∧ t.2.1*t.2.2≤U/v ↔ L<v*(t.2.1*t.2.2) ∧ v*(t.2.1*t.2.2)≤U := by
      rw [Nat.div_lt_iff_lt_mul hpv,Nat.le_div_iff_mul_le hpv,Nat.mul_comm (t.2.1*t.2.2) v]
    by_cases h : t.2.2.maxPrimeFac<v.minFac ∧ B<v*t.2.2.maxPrimeFac ∧ L<v*(t.2.1*t.2.2) ∧ v*(t.2.1*t.2.2)≤U <;>
      simp [Comparison.restrict,hcut,hdiv,h]
  change ‖∑ t ∈ S,∑ v ∈ V,_‖≤_
  rw [heq]
  apply hg.trans_eq
  have hex : (2*P)^(2*ε)=((2*P)^ε)^2 := by rw [←Real.rpow_mul_natCast (by positivity : 0≤2*P)];congr 1;push_cast;ring
  rw [hex];dsimp only [A,J];ring

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*}

/-- Sum a uniform bound over the exact (M,2M] row windows. The global product
cutoff supplies the column interval [N,4N] on each window, with 2MN=P. -/
theorem sum_typeII_windows_scaled (c : ℝ) (hc : 1≤c) (hc₂ : c≤2) (S : Finset ι) (T : Finset ℕ) (m : ι → ℕ) (f : ι → ℕ → ℂ)
    {P E : ℝ} {X : ℕ} (hp : 1024≤P) (hE : 0≤E) (hx : ∀ i ∈ S,m i≤X)
    (hr : ∀ i ∈ S,P^(2/3:ℝ)≤ c*(m i:ℝ) ∧ (m i:ℝ)≤2*P^(11/12:ℝ) ∧ (m i:ℝ)≤P)
    (hw : ∀ i ∈ S,∀ n ∈ T,f i n≠0 → P<(m i:ℝ)*n ∧ (m i:ℝ)*n≤2*P)
    (h : ∀ (M : ℕ) (N : ℝ) (A : Finset ι) (V : Finset ℕ),0<M → (M:ℝ)≤P →
      0<N → N≤M → 2*(M:ℝ)*N=P → P^(2/3:ℝ)≤c*(2*(M:ℝ)) → (M:ℝ)≤2*P^(11/12:ℝ) →
      A⊆S → V⊆T → (∀ i ∈ A,m i ∈ Ioc M (2*M)) →
      (∀ v ∈ V,N≤(v:ℝ) ∧ (v:ℝ)≤4*N) → ‖∑ i ∈ A,∑ v ∈ V,f i v‖≤E) :
    ‖∑ i ∈ S,∑ v ∈ T,f i v‖≤((Nat.log 2 X+1:ℕ):ℝ)*E := by
  classical
  let j (i : ι) := Nat.log 2 (m i-1)
  let U := range (Nat.log 2 X+1)
  have hp₀ : 0<P := by linarith
  have hp₁ : 1≤P := by linarith
  have he : 8≤P^(1/3:ℝ) := by
    calc 8=((8:ℝ)^3)^(1/3:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤8)];norm_num
         _≤_ := Real.rpow_le_rpow (by positivity) (by norm_num;linarith) (by norm_num)
  have hpow : 8*P≤(P^(2/3:ℝ))^2 := by
    calc _≤P^(1/3:ℝ)*P := mul_le_mul_of_nonneg_right he hp₀.le
         _=_ := by
           rw [←Real.rpow_mul_natCast hp₀.le]
           conv_lhs => rhs;rw [←Real.rpow_one P]
           rw [←Real.rpow_add hp₀];norm_num
  have hi (i : ι) (hs : i∈S) : 1< m i := by
    have h₂ := Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num : (1/3:ℝ)≤2/3)
    exact_mod_cast (show (1:ℝ)< m i by linarith only [he,h₂,(hr i hs).1,mul_le_mul_of_nonneg_right hc₂ (Nat.cast_nonneg (α:=ℝ) (m i))])
  have hrow (i : ι) (hs : i∈S) : m i∈Ioc (2^(j i)) (2*2^(j i)) := by
    have hh := hi i hs
    have h₁ := Nat.pow_log_le_self 2 (by omega : m i-1≠0)
    have h₂ := Nat.lt_pow_succ_log_self (by decide : 1<2) (m i-1)
    rw [pow_succ,mul_comm] at h₂
    change _∈Ioc (2^Nat.log 2 (m i-1)) _
    dsimp only [j]
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hU (i : ι) (hs : i∈S) : j i∈U := mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
    ((Nat.sub_le _ _).trans (hx i hs))))
  rw [←sum_fiberwise_of_maps_to hU]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k ∈ U,E := by
      apply sum_le_sum
      intro k _
      let A := S.filter fun i => j i=k
      by_cases ha : A.Nonempty
      · obtain ⟨i,hi⟩ := ha
        let M := 2^k
        let N := P/(2*(M:ℝ))
        let V : Finset ℕ := T.filter fun (v : ℕ) => N≤(v:ℝ) ∧ (v:ℝ)≤4*N
        have hm : 0<M := pow_pos (by decide) _
        have hm₀ : 0<(M:ℝ) := Nat.cast_pos.mpr hm
        have hN : 0<N := div_pos hp₀ (by positivity)
        have hsc : 2*(M:ℝ)*N=P := by dsimp only [N];field_simp
        have hrows (t : ι) (ht : t∈A) : m t∈Ioc M (2*M) := by
          dsimp only [M];rw [←(mem_filter.mp ht).2];exact hrow t (mem_filter.mp ht).1
        have hleft : (M:ℝ)< m i := by exact_mod_cast (mem_Ioc.mp (hrows i hi)).1
        have hright : (m i:ℝ)≤2*(M:ℝ) := by exact_mod_cast (mem_Ioc.mp (hrows i hi)).2
        obtain ⟨hlo,hhi,hMP⟩ := hr i (mem_filter.mp hi).1
        have hlo' := hlo.trans (mul_le_mul_of_nonneg_left hright (zero_le_one.trans hc))
        have hlo₄ : P^(2/3:ℝ)≤4*(M:ℝ) := by linarith only [hlo',mul_le_mul_of_nonneg_right hc₂ (by positivity : 0≤2*(M:ℝ))]
        have hNM : N≤M := by
          apply (div_le_iff₀ (by positivity : 0<2*(M:ℝ))).mpr
          have hh := pow_le_pow_left₀ (Real.rpow_nonneg hp₀.le _) hlo₄ 2
          nlinarith only [hpow,hh]
        have heq : ∑ t ∈ A,∑ v ∈ T,f t v = ∑ t ∈ A,∑ v ∈ V,f t v := by
          apply sum_congr rfl
          intro t ht
          symm
          apply sum_subset (filter_subset _ _)
          intro v hv hn
          by_contra hnon
          obtain ⟨hpos,hneg⟩ := hw t (mem_filter.mp ht).1 v hv hnon
          have hl' : (M:ℝ)≤ m t := by exact_mod_cast (mem_Ioc.mp (hrows t ht)).1.le
          have hr' : (m t:ℝ)≤2*(M:ℝ) := by exact_mod_cast (mem_Ioc.mp (hrows t ht)).2
          apply hn
          refine mem_filter.mpr ⟨hv,?_,?_⟩
          · apply (div_le_iff₀ (by positivity : 0<2*(M:ℝ))).mpr
            nlinarith only [hpos,mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg v)]
          · have hle := (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg v)).trans hneg
            apply (le_of_mul_le_mul_left _ hm₀)
            nlinarith only [hle,hsc]
        change ‖∑ t ∈ A,∑ v ∈ T,f t v‖≤E
        rw [heq]
        exact h M N A V hm (hleft.le.trans hMP) hN hNM hsc hlo' (hleft.le.trans hhi)
          (filter_subset _ _) (filter_subset _ _) hrows (fun v hv => (mem_filter.mp hv).2)
      · change ‖∑ t ∈ A,∑ v ∈ T,f t v‖≤E
        rw [not_nonempty_iff_eq_empty.mp ha,sum_empty,norm_zero];exact hE
    _ = _ := by simp only [U,sum_const,card_range,nsmul_eq_mul]


theorem sum_typeII_windows (S : Finset ι) (T : Finset ℕ) (m : ι → ℕ) (f : ι → ℕ → ℂ)
    {P E : ℝ} {X : ℕ} (hp : 1024≤P) (hE : 0≤E) (hx : ∀ i ∈ S,m i≤X)
    (hr : ∀ i ∈ S,P^(2/3:ℝ)≤ m i ∧ (m i:ℝ)≤2*P^(11/12:ℝ) ∧ (m i:ℝ)≤P)
    (hw : ∀ i ∈ S,∀ n ∈ T,f i n≠0 → P<(m i:ℝ)*n ∧ (m i:ℝ)*n≤2*P)
    (h : ∀ (M : ℕ) (N : ℝ) (A : Finset ι) (V : Finset ℕ),0<M → (M:ℝ)≤P →
      0<N → N≤M → 2*(M:ℝ)*N=P → P^(2/3:ℝ)≤2*(M:ℝ) → (M:ℝ)≤2*P^(11/12:ℝ) →
      A⊆S → V⊆T → (∀ i ∈ A,m i ∈ Ioc M (2*M)) →
      (∀ v ∈ V,N≤(v:ℝ) ∧ (v:ℝ)≤4*N) → ‖∑ i ∈ A,∑ v ∈ V,f i v‖≤E) :
    ‖∑ i ∈ S,∑ v ∈ T,f i v‖≤((Nat.log 2 X+1:ℕ):ℝ)*E := by
  simpa only [one_mul] using sum_typeII_windows_scaled 1 (le_refl 1) (by norm_num) S T m f hp hE hx
    (by simpa only [one_mul] using hr) hw (by simpa only [one_mul] using h)

/-- On the medium-divisor and canonical-cut tails, the column between P^(1/12)
and P^(1/3) and the product cutoff alone supply every dyadic range hypothesis. -/
theorem sum_typeII_sparse_scaled (c : ℝ) (hc : 1≤c) (hc₂ : c≤2) (S : Finset ι) (T : Finset ℕ) (m : ι → ℕ) (f : ι → ℕ → ℂ)
    {P E : ℝ} (hp : 4096≤P) (hE : 0≤E)
    (hw : ∀ i ∈ S,∀ n ∈ T,f i n≠0 →
      P<(m i:ℝ)*n ∧ (m i:ℝ)*n≤2*P ∧ P^(1/12:ℝ)≤n ∧ (n:ℝ)≤c*P^(1/3:ℝ))
    (h : ∀ (M : ℕ) (N : ℝ) (A : Finset ι) (V : Finset ℕ),0<M → (M:ℝ)≤P →
      0<N → N≤M → 2*(M:ℝ)*N=P → P^(2/3:ℝ)≤c*(2*(M:ℝ)) → (M:ℝ)≤2*P^(11/12:ℝ) →
      A⊆S → V⊆T → (∀ i ∈ A,m i ∈ Ioc M (2*M)) →
      (∀ v ∈ V,N≤(v:ℝ) ∧ (v:ℝ)≤4*N) → ‖∑ i ∈ A,∑ v ∈ V,f i v‖≤E) :
    ‖∑ i ∈ S,∑ v ∈ T,f i v‖≤((Nat.log 2 ⌊P⌋₊+1:ℕ):ℝ)*E := by
  let D := S.filter fun i => ∃ n∈T,f i n≠0
  have hp₀ : 0<P := by linarith
  have hsub : D⊆S := filter_subset _ _
  have he : 2≤P^(1/12:ℝ) := by
    calc 2=((2:ℝ)^12)^(1/12:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)];norm_num
         _≤_ := Real.rpow_le_rpow (by positivity) (by norm_num;linarith) (by norm_num)
  have hr (i : ι) (hi : i∈D) : P^(2/3:ℝ)≤c*(m i:ℝ) ∧ (m i:ℝ)≤2*P^(11/12:ℝ) ∧ (m i:ℝ)≤P := by
    obtain ⟨n,hn,hnz⟩ := (mem_filter.mp hi).2
    obtain ⟨hl,hu,hnl,hnu⟩ := hw i (hsub hi) n hn hnz
    refine ⟨?_,?_,?_⟩
    · apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hp₀ (1/3:ℝ))).mp
      rw [←Real.rpow_add hp₀,show (2/3+1/3:ℝ)=1 by norm_num,Real.rpow_one]
      calc _ ≤ (m i:ℝ)*(c*P^(1/3:ℝ)) := hl.le.trans (mul_le_mul_of_nonneg_left hnu (Nat.cast_nonneg _))
           _ = _ := by ring
    · apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hp₀ (1/12:ℝ))).mp
      rw [mul_assoc,←Real.rpow_add hp₀,show (11/12+1/12:ℝ)=1 by norm_num,Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left hnl (Nat.cast_nonneg _)).trans hu
    · linarith only [(mul_le_mul_of_nonneg_left (he.trans hnl) (Nat.cast_nonneg (m i))).trans hu]
  have hsum : ∑ i ∈ D,∑ n ∈ T,f i n=∑ i ∈ S,∑ n ∈ T,f i n := by
    apply sum_subset hsub
    intro i hi hn
    apply sum_eq_zero
    intro n htn
    by_contra hh
    exact hn (mem_filter.mpr ⟨hi,n,htn,hh⟩)
  rw [←hsum]
  exact sum_typeII_windows_scaled c hc hc₂ D T m f (by linarith) hE
    (fun i hi => (Nat.le_floor_iff hp₀.le).mpr (hr i hi).2.2) hr
    (fun i hi n hn hh => ⟨(hw i (hsub hi) n hn hh).1,(hw i (hsub hi) n hn hh).2.1⟩)
    (fun M N A V hM hMP hN hNM hsc hlo hhi hA => h M N A V hM hMP hN hNM hsc hlo hhi (hA.trans hsub))

theorem sum_typeII_sparse (S : Finset ι) (T : Finset ℕ) (m : ι → ℕ) (f : ι → ℕ → ℂ)
    {P E : ℝ} (hp : 4096≤P) (hE : 0≤E)
    (hw : ∀ i ∈ S,∀ n ∈ T,f i n≠0 →
      P<(m i:ℝ)*n ∧ (m i:ℝ)*n≤2*P ∧ P^(1/12:ℝ)≤n ∧ (n:ℝ)≤P^(1/3:ℝ))
    (h : ∀ (M : ℕ) (N : ℝ) (A : Finset ι) (V : Finset ℕ),0<M → (M:ℝ)≤P →
      0<N → N≤M → 2*(M:ℝ)*N=P → P^(2/3:ℝ)≤2*(M:ℝ) → (M:ℝ)≤2*P^(11/12:ℝ) →
      A⊆S → V⊆T → (∀ i ∈ A,m i ∈ Ioc M (2*M)) →
      (∀ v ∈ V,N≤(v:ℝ) ∧ (v:ℝ)≤4*N) → ‖∑ i ∈ A,∑ v ∈ V,f i v‖≤E) :
    ‖∑ i ∈ S,∑ v ∈ T,f i v‖≤((Nat.log 2 ⌊P⌋₊+1:ℕ):ℝ)*E := by
  simpa only [one_mul] using sum_typeII_sparse_scaled 1 (le_refl 1) (by norm_num) S T m f hp hE
    (by simpa only [one_mul] using hw) (by simpa only [one_mul] using h)

end
end KawadaWooley.QuarticKumchev
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Bilinear
open scoped Classical
noncomputable section

def productPhase (P α : ℝ) := phase 4 α (fun n : ℕ => ⌊P/n⌋₊) (fun n : ℕ => ⌊2*P/n⌋₊)

private theorem phase_support {n m : ℕ} {P α : ℝ} (hp : 0≤P) (hn : 0<n)
    (h : productPhase P α m n≠0) : P<(m:ℝ)*n ∧ (m:ℝ)*n≤2*P := by
  have := Nat.cast_pos (α:=ℝ).mpr hn
  have hm : m∈Ioc ⌊P/n⌋₊ ⌊2*P/n⌋₊ := by
    by_contra hh
    simp [productPhase,phase,hh] at h
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
  exact ⟨(div_lt_iff₀ this).mp ((Nat.floor_lt (by positivity)).mp h₁),
    (le_div_iff₀ this).mp ((Nat.le_floor_iff (by positivity)).mp h₂)⟩

def mediumTerm (L U : ℕ) (u : ℕ → ℂ) (P α : ℝ) (t : (ℕ×ℕ)) (v : ℕ) :=
  if L<v*t.2 ∧ v*t.2≤U then
    u t.1*(ArithmeticFunction.moebius v:ℂ)*productPhase P α (t.1*t.2) v else 0

/-- The complete medium-divisor tail over all dyadic row scales,
with the exact product phase, original weights and all coupled cutoffs. -/
theorem medium_sieve_global {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P α : ℝ} {q a L U s : ℕ} (T : Finset ℕ) (S : Finset (ℕ×ℕ)) (u : ℕ → ℂ),
      4096≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P α a q → (∀ v ∈ T,P^(1/12:ℝ)≤v ∧ (v:ℝ)≤P^(1/3:ℝ)) →
      (∀ t ∈ S,‖u t.1‖≤1) → L≤U →
      ‖∑ t ∈ S,∑ v ∈ T.filter (fun v => v∣s),mediumTerm L U u P α t v‖ ≤
        ((Nat.log 2 ⌊P⌋₊+1:ℕ):ℝ)*(((Nat.log 2 (max (2*⌊P⌋₊) U)+2:ℕ):ℝ)^2*C*(2*P)^ε*P^(23/24+ε)*(1+Real.log (2*P))) := by
  obtain ⟨C,hC,h⟩ := medium_sieve_block hε
  refine ⟨C,hC,?_⟩
  intro P α q a L U s T S u hp hα hq hc hQ he hH hT hu hLU
  have hp₀ : 0<P := by linarith
  have hlog : 0≤1+Real.log (2*P) := by linarith only [Real.log_nonneg (by linarith : 1≤2*P)]
  apply sum_typeII_sparse S (T.filter (fun v => v∣s)) (fun t : ℕ×ℕ => t.1*t.2) (mediumTerm L U u P α) hp (by positivity)
  · intro t _ v hv hnon
    have hts := hT v (mem_filter.mp hv).1
    have hv₀ : 0<v := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hp₀ _).trans_le hts.1)
    have hph : productPhase P α (t.1*t.2) v≠0 := by
      intro hh
      simp [mediumTerm,hh] at hnon
    exact ⟨(phase_support hp₀.le hv₀ hph).1,(phase_support hp₀.le hv₀ hph).2,hts⟩
  · intro M N A V hM hMP hN hNM hsc hlo hhi hA hV hrows hcols
    have hh := h (s:=s) V A u (fun n : ℕ => ⌊P/n⌋₊) (fun n : ℕ => ⌊2*P/n⌋₊)
      (by linarith : 1024≤P) hM (le_refl (2*M)) hMP hN hNM hsc hlo hhi hα hq hc hQ he hH
      hcols hrows (fun t ht => hu t (hA ht)) hLU
    have hfull : V.filter (fun v => v∣s)=V := filter_eq_self.mpr fun v hv => (mem_filter.mp (hV hv)).2
    rw [hfull] at hh
    change ‖∑ t ∈ A,∑ v ∈ V,mediumTerm L U u P α t v‖≤_
    apply hh.trans
    have hm : M≤⌊P⌋₊ := (Nat.le_floor_iff hp₀.le).mpr hMP
    have hcount : Nat.log 2 (max (2*M) U)+2≤Nat.log 2 (max (2*⌊P⌋₊) U)+2 :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) _
    gcongr

def largeTerm (B L U : ℕ) (u : ℕ → ℂ) (P α : ℝ) (t : triple) (v : ℕ) :=
  if t.2.2.maxPrimeFac<v.minFac ∧ B<v*t.2.2.maxPrimeFac ∧ L<v*(t.2.1*t.2.2) ∧ v*(t.2.1*t.2.2)≤U then
    (u t.1*(ArithmeticFunction.moebius t.2.2:ℂ))*(ArithmeticFunction.moebius v:ℂ)*productPhase P α (total t) v else 0

/-- The complete large-divisor tail over all dyadic row scales,
with the exact product phase, original weights and all coupled cutoffs. -/
theorem large_sieve_global {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {P α : ℝ} {q a B L U s : ℕ} (T : Finset ℕ) (S : Finset triple) (u : ℕ → ℂ),
      4096≤P → 0≤α → 0<q → a.Coprime q → (q:ℝ)≤P^(47/21:ℝ) → |(q:ℝ)*α-a|<1/P^(47/21:ℝ) →
      P^(1/3:ℝ)≤height P α a q → (∀ v ∈ T,P^(1/12:ℝ)≤v ∧ (v:ℝ)≤P^(1/3:ℝ)) →
      (∀ t ∈ S,‖u t.1‖≤1) → L≤U →
      ‖∑ t ∈ S,∑ v ∈ T.filter (fun v => v∣s),largeTerm B L U u P α t v‖ ≤
        ((Nat.log 2 ⌊P⌋₊+1:ℕ):ℝ)*(((Nat.log 2 (4*⌊P⌋₊+U+B)+2:ℕ):ℝ)^4*C*(2*P)^(2*ε)*P^(23/24+ε)*(1+Real.log (2*P))) := by
  obtain ⟨C,hC,h⟩ := large_sieve_tail_block hε
  refine ⟨C,hC,?_⟩
  intro P α q a B L U s T S u hp hα hq hc hQ he hH hT hu hLU
  have hp₀ : 0<P := by linarith
  have hlog : 0≤1+Real.log (2*P) := by linarith only [Real.log_nonneg (by linarith : 1≤2*P)]
  apply sum_typeII_sparse S (T.filter (fun v => v∣s)) total (largeTerm B L U u P α) hp (by positivity)
  · intro t _ v hv hnon
    have hts := hT v (mem_filter.mp hv).1
    have hv₀ : 0<v := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hp₀ _).trans_le hts.1)
    have hph : productPhase P α (total t) v≠0 := by
      intro hh
      simp [largeTerm,hh] at hnon
    exact ⟨(phase_support hp₀.le hv₀ hph).1,(phase_support hp₀.le hv₀ hph).2,hts⟩
  · intro M N A V hM hMP hN hNM hsc hlo hhi hA hV hrows hcols
    have hh := h (B:=B) (s:=s) V A u (fun n : ℕ => ⌊P/n⌋₊) (fun n : ℕ => ⌊2*P/n⌋₊)
      (by linarith : 1024≤P) hM (le_refl (2*M)) hMP hN hNM hsc hlo hhi hα hq hc hQ he hH
      hcols hrows (fun t ht => hu t (hA ht)) hLU
    have hfull : V.filter (fun v => v∣s)=V := filter_eq_self.mpr fun v hv => (mem_filter.mp (hV hv)).2
    rw [hfull] at hh
    change ‖∑ t ∈ A,∑ v ∈ V,largeTerm B L U u P α t v‖≤_
    apply hh.trans
    have hm : M≤⌊P⌋₊ := (Nat.le_floor_iff hp₀.le).mpr hMP
    have hcount : Nat.log 2 (4*M+U+B)+2≤Nat.log 2 (4*⌊P⌋₊+U+B)+2 :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) _
    gcongr

end
end KawadaWooley.QuarticKumchev
end
