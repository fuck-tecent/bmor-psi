import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part038
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part040
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part031
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part034
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part036
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part037

section
namespace GoldbachDot.HinzHigherPrimePowers
open HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzBadPrimePowers HinzFiniteConductor
open HinzImprimitiveError HinzScalarPrimeInputs GoldenTypeI
open scoped Classical BigOperators

theorem prime_iff_prin {n : GI} (hn : n≠0) : Prime n ↔ Prime (prin n) :=
  (Ideal.span_singleton_prime hn).symm.trans (Ideal.prime_iff_isPrime (prin_ne hn)).symm

theorem lambdaI_prime {n : GI} (h : Prime n) : lambdaI (prin n)=primeWeight n := by
  rw [primeWeight,if_pos h]
  simpa using (lambdaI_power (prin n) ((prime_iff_prin h.ne_zero).mp h) 0)

theorem higher_power_remainder {n : GI} (hn : n≠0) (he : lambdaI (prin n)≠primeWeight n) :
    ¬Prime n ∧ ∃ (p : Ideal GI) (k : ℕ),Prime p ∧ prin n=p^(k+2) := by
  have hnp : ¬Prime n := fun hp=>he (lambdaI_prime hp)
  refine ⟨hnp,?_⟩
  have hz : lambdaI (prin n)≠0 := by simpa [primeWeight,hnp] using he
  by_cases hs : ∃ p : Ideal GI,Prime p ∧ ∃ j : ℕ,prin n=p^(j+1)
  · obtain ⟨p,hp,j,hj⟩:=hs
    cases j with
    | zero => simp only [zero_add,pow_one] at hj; exact (hnp ((prime_iff_prin hn).mpr (hj ▸ hp))).elim
    | succ j => exact ⟨p,j,hp,hj⟩
  · exact (hz (by rw [lambdaI,dif_neg hs])).elim

 

theorem remove_higher_powers {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hr : 1<r)
    (hw : 0<W) (hh : 0<H) (hx : 1≤W*H) (K : ℕ) (hK : W*H<(2:ℝ)^K) (A : Finset GI)
    (hA : ∀ n∈A,0<σ r n ∧ σ r n≤W ∧ 0<σ s n ∧ σ s n≤H)
    (c : GI→ℂ) (hc : ∀ n∈A,‖c n‖≤1) :
    ‖(∑ n∈A,(lambdaI (prin n):ℂ)*c n)-(∑ n∈A,(primeWeight n:ℂ)*c n)‖ ≤
      (3*Real.sqrt (W*H)+1)*(K:ℝ)^2*Real.log (W*H) := by
  let x:=W*H
  let S:=(bounded (Real.sqrt x)).filter Prime
  let E:=A.filter (fun n=>lambdaI (prin n)≠primeWeight n)
  let D (n : GI):=(lambdaI (prin n):ℂ)*c n-(primeWeight n:ℂ)*c n
  have hp {p} (hm : p∈S) : Prime p := (Finset.mem_filter.mp hm).2
  have h0 {n} (hn : n∈A) : n≠0 := by rintro rfl; simpa [σ] using (hA 0 hn).1
  have hN {n} (hn : n∈A) : normI (prin n)≤x := by
    obtain ⟨hr',hW,hs',hH⟩:=hA n hn
    exact (norm_prin tr nm hr'.le hs'.le) ▸ mul_le_mul hW hH hs'.le hw.le
  have hsub : E⊆ S.biUnion (powers A) := by
    intro n hn
    obtain ⟨ha,he⟩:=Finset.mem_filter.mp hn
    obtain ⟨hnp,p,k,hpp,he⟩:=higher_power_remainder (h0 ha) he
    have hle:=hN ha
    rw [he,normI_pow] at hle
    have hh' : normI p ^2 ≤ normI p^(k+2) := pow_le_pow_right₀ (normI_ge_one hpp.ne_zero) (by omega)
    have hmax : normI p≤Real.sqrt x := (Real.le_sqrt_of_sq_le (hh'.trans hle))
    have hmem : p∈S := Finset.mem_filter.mpr ⟨(mem_bounded (Real.sqrt_nonneg _)).mpr ⟨hpp.ne_zero,hmax⟩,hpp⟩
    exact Finset.mem_biUnion.mpr ⟨p,hmem,Finset.mem_filter.mpr ⟨ha,k+1,he⟩⟩
  have hnum (p) (hm : p∈S) : (powers A p).card≤K*K :=
    fixed_prime_box_count tr nm hh K hK (powers A p) p (hp hm) (by
      intro n hn; obtain ⟨ha,he⟩:= Finset.mem_filter.mp hn; exact ⟨he,hA n ha⟩)
  have hE : E.card ≤ S.card*(K*K) := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul S (powers A) _ hnum)
  have hs': (S.card:ℝ)≤3*Real.sqrt x+1 :=
    card_real tr nm hr (Real.sqrt_pos.mpr (mul_pos hw hh)) S (fun p hp=>
      (mem_bounded (Real.sqrt_nonneg _)).mp (Finset.mem_filter.mp hp).1)
  have hEr : (E.card:ℝ) ≤ (3*Real.sqrt x+1)*(K:ℝ)^2 := by
    have hEr' : (E.card:ℝ)≤(S.card:ℝ)*((K:ℝ)*(K:ℝ)) := by exact_mod_cast hE
    rw [←pow_two] at hEr'; exact hEr'.trans (mul_le_mul_of_nonneg_right hs' (sq_nonneg _))
  have hsum : ∑ n∈A,D n=∑ n∈E,D n := (Finset.sum_subset (Finset.filter_subset _ _) (by
    intro n ha hno
    have he : lambdaI (prin n)=primeWeight n := by simpa [E,ha] using hno
    simp [D,he])).symm
  have hval (n) (hn : n∈E) : ‖D n‖≤Real.log x := by
    obtain ⟨ha,he⟩:=Finset.mem_filter.mp hn
    have hnp:=(higher_power_remainder (h0 ha) he).1
    simp only [D,primeWeight,if_neg hnp,Complex.ofReal_zero,zero_mul,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hc n ha)).trans ((abs_lambdaI_le_log (prin_ne (h0 ha))).trans
      (Real.log_le_log (zero_lt_one.trans_le (normI_ge_one (prin_ne (h0 ha)))) (hN ha)))
  rw [←Finset.sum_sub_distrib]
  change ‖∑ n∈A,D n‖≤_
  rw [hsum]
  calc
    _ ≤ ∑ n∈E,‖D n‖ := norm_sum_le _ _
    _ ≤ ∑ _n∈E,Real.log x := Finset.sum_le_sum hval
    _ = (E.card:ℝ)*Real.log x := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hEr (Real.log_nonneg hx)
end GoldbachDot.HinzHigherPrimePowers

end

section
namespace GoldbachDot.HinzHighPrimeMean
open HinzHighConductor HinzVaughan HinzDivisorMoment HinzHigherPrimePowers HinzScalarPrimeInputs GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical BigOperators

theorem mean_bounded {d : GI} (hd : d≠0) (J : Finset (MulChar (GMod d) ℂ)) (f : MulChar (GMod d) ℂ→ℝ)
    {C : ℝ} (h0 : 0≤C) (h : ∀ χ∈J,f χ≤C) :
    (∑ χ∈J,f χ)/(Nat.card (GMod d)ˣ:ℝ)≤C := by
  let : Fintype (GMod d) := GoldenModulus.fintypeGMod hd
  let : Fintype (MulChar (GMod d) ℂ) := Fintype.ofFinite _
  have hcard : J.card≤Nat.card (GMod d)ˣ := by
    rw [Nat.card_eq_fintype_card,←GoldenModulus.card_mulchar_eq_card_units]
    exact Finset.card_le_univ J
  have hp : 0<(Nat.card (GMod d)ˣ:ℝ) := by rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ _χ∈J,C := Finset.sum_le_sum h
    _ = (J.card:ℝ)*C := by simp
    _ ≤ _ := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) h0

theorem count_moduli {r s T : ℝ} (tr : r+s=1) (nm : r*s= -1) (hr : 1<r) (hT : 0<T)
    (D : Finset GI) (hd : ∀ d∈D,d≠0 ∧ normI (prin d)≤T) (hi : (D:Set GI).InjOn prin) :
    (D.card:ℝ)≤3*T+1 := by
  have hh:=card_real tr nm hr hT (D.image prin) (by
    intro I hI; obtain ⟨d,hd',rfl⟩:=Finset.mem_image.mp hI; exact ⟨prin_ne (hd d hd').1,(hd d hd').2⟩)
  rwa [Finset.card_image_of_injOn hi] at hh

noncomputable def c₀ : ℝ := (3+1/Real.log 2)^2

theorem error_budget {x Q : ℝ} (hx : 1≤x) (hQ : 1≤Q) (K A : ℕ)
    (hK : (K:ℝ)+1 ≤ (3+1/Real.log 2)*(1+Real.log x))
    (hQ' : Q≤Real.sqrt x/(1+Real.log x)^(A+3)) :
    (3*Q+1)*((3*Real.sqrt x+1)*(K:ℝ)^2*Real.log x) ≤ 16*c₀*x/(1+Real.log x)^A := by
  let L:=1+Real.log x
  have hl : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hx]
  have hl0:=zero_lt_one.trans_le hl
  have hs : 1≤Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hs0:=Real.sqrt_nonneg x
  have hk': (K:ℝ)^2≤c₀*L^2 := by
    rw [c₀,←mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (K:ℝ)≤(3+1/Real.log 2)*L) 2
  have he : (3*Real.sqrt x+1)*(K:ℝ)^2*Real.log x ≤ 4*Real.sqrt x*(c₀*L^2)*L :=
    mul_le_mul (mul_le_mul (by linarith) hk' (sq_nonneg _) (by positivity)) (by dsimp [L]; linarith)
      (Real.log_nonneg hx) (by have h:=sq_nonneg (3+1/Real.log 2); dsimp [c₀]; positivity)
  calc
    _ ≤ (4*Q)*(4*Real.sqrt x*(c₀*L^2)*L) := mul_le_mul (by linarith) he (by
      have h:=Real.log_nonneg hx; positivity) (by linarith)
    _ ≤ (4*(Real.sqrt x/L^(A+3)))*(4*Real.sqrt x*(c₀*L^2)*L) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ' (by norm_num))
      dsimp [c₀]; positivity
    _ = _ := by
      change _ = 16*c₀*x/L^A
      rw [pow_add]; field_simp [hl0.ne']; rw [Real.sq_sqrt (zero_le_one.trans hx)]; ring

noncomputable def pmax {r s W H : ℝ} (tr : r+s=1) (nm : r*s= -1) (hw : 0<W) (hh : 0<H)
    {d : GI} (χ : MulChar (GMod d) ℂ) := ⨆ z : ℝ×ℝ, ‖primeSum tr nm hw hh (prin d) χ z‖

 

theorem high_prime_mean {r s W H Q : ℝ} (tr : r+s=1) (nm : r*s= -1) (hr : 1<r)
    (hw : 0<W) (hh : 0<H) (hx : 1≤W*H) (hL : 2≤1+Real.log (W*H)) (hQ : 1≤Q) (A : ℕ)
    (hQ' : Q≤Real.sqrt (W*H)/(1+Real.log (W*H))^(5*A+37)) (D : Finset GI)
    (hd : ∀ d∈D,d≠0 ∧ 2*(1+Real.log (W*H))^(A+7)≤normI (prin d) ∧ normI (prin d)≤Q)
    (hi : (D:Set GI).InjOn prin) (J : ∀ d : GI,Finset (MulChar (GMod d) ℂ))
    (hJ : ∀ d∈D,∀ χ∈J d,GoldenGauss.PrimitiveOnCongruenceKernels χ) :
    (∑ d∈D,(∑ χ∈J d,pmax tr nm hw hh χ)/(Nat.card (GMod d)ˣ:ℝ)) ≤
      (highConstant A+16*c₀)*(W*H)/(1+Real.log (W*H))^A := by
  let x:=W*H
  let L:=1+Real.log x
  let lm (d : GI) (χ : MulChar (GMod d) ℂ) := ⨆ z : ℝ×ℝ,‖boxΛ tr nm hw hh χ z‖
  obtain ⟨K,hK,hK'⟩:=choose_dyadic_depth x hx
  let E:=(3*Real.sqrt x+1)*(K:ℝ)^2*Real.log x
  have hE : 0≤E := by dsimp [E]; have h:=Real.log_nonneg hx; positivity
  have hpt (d) (hm : d∈D) (χ : MulChar (GMod d) ℂ) : pmax tr nm hw hh χ ≤ lm d χ+E := by
    apply ciSup_le; intro z
    let S:=cutoffPoints tr nm 0 0 hw hh z.1 z.2
    have hc:=remove_higher_powers tr nm hr hw hh hx K hK S (by
      intro n hn; have ht:=(mem_cellPoints tr nm hw hh n).mp (Finset.mem_filter.mp hn).1
      simpa only [inCell,zero_add] using ht) (fun n=>χ (GoldenMultiplicativeSieve.reduce d n))
      (fun n _=>GoldenMultiplicativeSieve.norm_reduced_char_le_one (hd d hm).1 χ n)
    change ‖boxΛ tr nm hw hh χ z-primeSum tr nm hw hh (prin d) χ z‖≤E at hc
    have hm' := le_ciSup (f:=fun z : ℝ×ℝ=>‖boxΛ tr nm hw hh χ z‖) (finite_boxΛ tr nm hw hh χ).bddAbove z
    calc
      _ = ‖boxΛ tr nm hw hh χ z-(boxΛ tr nm hw hh χ z-primeSum tr nm hw hh (prin d) χ z)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hm' hc)
  have hmean (d) (hm : d∈D) : (∑ χ∈J d,pmax tr nm hw hh χ)/(Nat.card (GMod d)ˣ:ℝ) ≤
      (∑ χ∈J d,lm d χ)/(Nat.card (GMod d)ˣ:ℝ)+E := by
    have hNo := mean_bounded (hd d hm).1 (J d) (fun _=>E) hE (fun _ _=>le_refl _)
    calc
      _ ≤ (∑ χ∈J d,(lm d χ+E))/(Nat.card (GMod d)ˣ:ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun χ _=>hpt d hm χ)) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [Finset.sum_add_distrib,add_div]; exact add_le_add le_rfl hNo
  have hc:=count_moduli tr nm hr (zero_lt_one.trans_le hQ) D (fun d hm=>⟨(hd d hm).1,(hd d hm).2.2⟩) hi
  have hHl : 1≤L := by linarith
  have hql := hQ'.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (pow_pos (zero_lt_one.trans_le hHl) _)
    (pow_le_pow_right₀ hHl (by omega : A+3≤5*A+37)))
  have heB := (mul_le_mul_of_nonneg_right hc hE).trans (error_budget hx hQ K A hK' hql)
  have hhigh:=high_conductor_lambda tr nm hr hw hh hx hL hQ A hQ' D hd hi J hJ
  calc
    _ ≤ ∑ d∈D,((∑ χ∈J d,lm d χ)/(Nat.card (GMod d)ˣ:ℝ)+E) := Finset.sum_le_sum hmean
    _ ≤ highConstant A*x/L^A+16*c₀*x/L^A := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]; exact add_le_add hhigh heB
    _ = _ := by dsimp [x,L]; ring
end GoldbachDot.HinzHighPrimeMean

end

section
namespace GoldbachDot.HinzAPOrthogonality
open scoped Classical BigOperators
variable {R : Type*} [CommRing R] [Fintype R] [Fintype (MulChar R ℂ)]
 

private lemma enoughRoots (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity ℂ n :=
  ⟨⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩,
    inferInstance⟩

private theorem sum_character_values (x : R) :
    ∑ χ : MulChar R ℂ, χ x = if x = 1 then (Fintype.card (MulChar R ℂ) : ℂ) else 0 := by
  classical
  have : NeZero (Monoid.exponent Rˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent Rˣ) := enoughRoots _
  by_cases hx : x=1
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    obtain ⟨χ,hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ hx
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ (fun _ => rfl)

theorem sum_character_cross {a : R} (ha : IsUnit a) (b : R) :
    ∑ χ : MulChar R ℂ, χ⁻¹ a * χ b =
      if a=b then (Fintype.card (MulChar R ℂ) : ℂ) else 0 := by
  classical
  rcases ha with ⟨u,rfl⟩
  have hr (χ : MulChar R ℂ) : χ⁻¹ (u:R) * χ b = χ (((u⁻¹ : Rˣ):R)*b) := by
    rw [map_mul]
    congr 1
    have h₁ : χ (u:R) * χ ((u⁻¹ : Rˣ):R) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have h₂ : χ (u:R) * χ⁻¹ (u:R) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
    exact mul_left_cancel₀ ((MulChar.apply_ne_zero_iff).mpr u.isUnit) (h₂.trans h₁.symm)
  simp_rw [hr,sum_character_values]
  have hiff : (((u⁻¹ : Rˣ):R)*b=1) ↔ (u:R)=b := by
    constructor
    · intro h
      have h' := congrArg (fun t : R => (u:R)*t) h
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at h'
      exact h'.symm
    · rintro rfl
      rw [← Units.val_mul,inv_mul_cancel,Units.val_one]
  simp [hiff]


theorem ap_inversion {α : Type*} (S : Finset α) (a : Rˣ) (f : α→R) (w : α→ℂ) :
    (Fintype.card Rˣ:ℂ) * (∑ n∈S with f n=(a:R),w n) =
      ∑ χ : MulChar R ℂ,χ⁻¹ (a:R)*(∑ n∈S,w n*χ (f n)) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  calc
    _ = w n*(if (a:R)=f n then (Fintype.card (MulChar R ℂ):ℂ) else 0) := by
      rw [GoldenModulus.card_mulchar_eq_card_units]; by_cases h : f n=(a:R)
      · simp [h,mul_comm]
      · simp [h,Ne.symm h]
    _ = _ := by rw [←sum_character_cross a.isUnit (f n),Finset.mul_sum]; apply Finset.sum_congr rfl; intro χ _; ring

theorem ap_centered {α : Type*} (S : Finset α) (a : Rˣ) (f : α→R) (w : α→ℂ) (M : ℂ) :
    ‖(∑ n∈S with f n=(a:R),w n)-M/(Fintype.card Rˣ:ℂ)‖ ≤
      (‖(∑ n∈S,w n*(1:MulChar R ℂ) (f n))-M‖ +
        ∑ χ∈(Finset.univ.erase (1:MulChar R ℂ)),‖∑ n∈S,w n*χ (f n)‖)/(Fintype.card Rˣ:ℝ) := by
  classical
  let T (χ : MulChar R ℂ):=∑ n∈S,w n*χ (f n)
  let V:=(∑ n∈S with f n=(a:R),w n)
  let D:=(Fintype.card Rˣ:ℝ)
  have hd : 0<D := by dsimp [D]; exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty Rˣ))
  have hd' : (D:ℂ)≠0 := by exact_mod_cast hd.ne'
  have H:=ap_inversion S a f w
  change (D:ℂ)*V=∑ χ : MulChar R ℂ,χ⁻¹ (a:R)*T χ at H
  let U:=Finset.univ.erase (1:MulChar R ℂ)
  have he : (D:ℂ)*V=T 1+∑ χ∈U,χ⁻¹ (a:R)*T χ := by
    rw [H,←Finset.sum_erase_add _ _ (Finset.mem_univ (1:MulChar R ℂ))]
    simp only [inv_one,MulChar.one_apply a.isUnit,one_mul]; rw [add_comm]
  have he' : V-M/(D:ℂ)=((T 1-M)+(∑ χ∈U,χ⁻¹ (a:R)*T χ))/(D:ℂ) := by
    apply (eq_div_iff hd').mpr; rw [sub_mul,div_mul_cancel₀ _ hd',mul_comm V,he]; ring
  change ‖V-M/(D:ℂ)‖ ≤ (‖T 1-M‖+∑ χ∈U,‖T χ‖)/D
  rw [he',norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro χ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (HinzImprimitiveError.norm_char_le_one (χ⁻¹) _)
end GoldbachDot.HinzAPOrthogonality

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMobius
open GoldenDirectSieve UniqueFactorizationMonoid
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

theorem quotient_unit_iff_ideal_coprime (β : GZ) (q : Id) :
    IsUnit (Ideal.Quotient.mk q β) ↔ IsCoprime (prin β) q := by
  let f := Ideal.Quotient.mk q
  constructor
  · intro h
    obtain ⟨b,hb⟩ := isUnit_iff_dvd_one.mp h
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective b
    have hh : f (1-β*c) = 0 := by
      change 1 = f β * f c at hb
      rw [map_sub,map_one,map_mul,←hb,sub_self]
    exact Ideal.isCoprime_iff_exists.mpr ⟨β*c,Ideal.mem_span_singleton.mpr ⟨c,rfl⟩,
      1-β*c,Ideal.Quotient.eq_zero_iff_mem.mp hh,by ring⟩
  · intro h
    obtain ⟨a,ha,b,hb,hab⟩ := Ideal.isCoprime_iff_exists.mp h
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hh := congrArg f hab
    rw [map_add,map_mul,show f b=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero,map_one] at hh
    exact isUnit_iff_dvd_one.mpr ⟨f c,hh.symm⟩

noncomputable def switchedCharSum {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) {q : Id}
    (χ : MulChar (GI ⧸ q) ℂ) : ℂ :=
  ∑ β∈strictBox htr hnm hr hs, (paperA₀ ξ x β:ℂ)*χ (Ideal.Quotient.mk q β)

noncomputable def nonprincipalCharMass {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x : ℝ) (q : Id) : ℝ :=
  if hq : q≠⊥ then
    letI : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq
    letI : Fintype (GI ⧸ q) := Fintype.ofFinite _
    letI : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
    ∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ), ‖switchedCharSum htr hnm ξ hr hs x χ‖
  else 0

theorem switched_principal_deviation {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    (q : Id) (_hq : q≠⊥) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    ‖switchedCharSum htr hnm ξ hr hs x (1:MulChar (GI ⧸ q) ℂ)-(M:ℂ)‖ =
      principalNonunitMass htr hnm ξ hr hs x q := by
  let x := σ r ξ*σ s ξ
  let A := paperA₀ ξ x
  let B := strictBox htr hnm hr hs
  let M := ∑ β∈B,A β
  let N := principalNonunitMass htr hnm ξ hr hs x q
  have hA (b : GZ) : 0≤A b := Finset.sum_nonneg (fun m hm => rowWeight_nonneg hx hm b)
  have hN : 0≤N := Finset.sum_nonneg (fun b _ => hA b)
  have hsplit : (∑ b∈B with IsCoprime (prin b) q,A b)+N=M :=
    Finset.sum_filter_add_sum_filter_not B (fun b=>IsCoprime (prin b) q) A
  have hP : switchedCharSum htr hnm ξ hr hs x (1:MulChar (GI ⧸ q) ℂ) =
      (∑ b∈B with IsCoprime (prin b) q,(A b:ℂ)) := by
    unfold switchedCharSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : IsCoprime (prin b) q
    · rw [MulChar.one_apply ((quotient_unit_iff_ideal_coprime b q).mpr hb),mul_one,ite_eq_left hb]
    · rw [MulChar.map_nonunit _ (fun he => hb ((quotient_unit_iff_ideal_coprime b q).mp he)),
        mul_zero,ite_eq_right hb]
  change ‖switchedCharSum htr hnm ξ hr hs x (1:MulChar (GI ⧸ q) ℂ)-(M:ℂ)‖=N
  rw [hP,←Complex.ofReal_sum,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [show (∑ b∈B with IsCoprime (prin b) q,A b)-M = -N by linarith only [hsplit]]
  rw [abs_neg,abs_of_nonneg hN]

theorem switched_centered_char_bound {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    {q : Id} {z : ℝ} (hq : q∈selbergBigLevel ξ z) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    |switchedProgression htr hnm ξ hr hs x q-M/(phi q:ℝ)| ≤
      (principalNonunitMass htr hnm ξ hr hs x q+nonprincipalCharMass htr hnm ξ hr hs x q)/(phi q:ℝ) := by
  let x := σ r ξ*σ s ξ
  let B := strictBox htr hnm hr hs
  let M := ∑ b∈B,paperA₀ ξ x b
  have hq₀ := (selberg_big_squarefree hq).1
  let : Finite (GI ⧸ q) := Ring.HasFiniteQuotients.finiteQuotient hq₀
  let : Fintype (GI ⧸ q) := Fintype.ofFinite _
  let : Fintype (MulChar (GI ⧸ q) ℂ) := Fintype.ofFinite _
  let f := Ideal.Quotient.mk q
  obtain ⟨a,ha⟩ := switched_modulus_unit (mem_selbergBigLevel.mp hq).1
  have hAP := HinzAPOrthogonality.ap_centered B a f (fun b => (paperA₀ ξ x b:ℂ)) (M:ℂ)
  have hbf : B.filter (fun b => f b = (a:GI ⧸ q)) = B.filter (fun b => q∣prin (ξ-b)) := by
    ext b
    simp only [Finset.mem_filter,dvd_complement_iff_residue]
    change (_ ∧ f b=(a:GI ⧸ q)) ↔ _ ∧ f ξ=f b
    rw [show (a:GI ⧸ q)=f ξ from ha]
    exact and_congr_right (fun _ => eq_comm)
  have hphi : Fintype.card (GI ⧸ q)ˣ = phi q := (Nat.card_eq_fintype_card (α:=(GI ⧸ q)ˣ)).symm
  rw [hbf,hphi,←Complex.ofReal_sum] at hAP
  change ‖(switchedProgression htr hnm ξ hr hs x q:ℂ)-(M:ℂ)/(phi q:ℂ)‖ ≤
    (‖switchedCharSum htr hnm ξ hr hs x (1:MulChar (GI ⧸ q) ℂ)-(M:ℂ)‖+
      ∑ χ∈Finset.univ.erase (1 : MulChar (GI ⧸ q) ℂ), ‖switchedCharSum htr hnm ξ hr hs x χ‖)/(phi q:ℝ) at hAP
  rw [←Complex.ofReal_natCast,←Complex.ofReal_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    switched_principal_deviation htr hnm ξ hr hs hx q hq₀] at hAP
  simpa only [nonprincipalCharMass,dite_eq_left hq₀] using hAP


 

noncomputable def paperSigmaFour {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) : ℝ :=
  ∑ q∈selbergBigLevel ξ z, (muI q)^2*weight 3 q/(phi q:ℝ) *
    nonprincipalCharMass htr hnm ξ hr hs x q

theorem paperSigmaFour_eq {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (x z : ℝ) :
    paperSigmaFour htr hnm ξ hr hs x z =
      ∑ q∈selbergBigLevel ξ z, weight 3 q/(phi q:ℝ) *
        nonprincipalCharMass htr hnm ξ hr hs x q := by
  unfold paperSigmaFour
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hsq : (normalizedFactors q).Nodup := (selberg_big_squarefree hq).2
  have ha : |muI q|=1 := by simp [muI,hsq,abs_pow]
  have hs : (muI q)^2=1 := by rw [←sq_abs,ha,one_pow]
  rw [hs,one_mul]

theorem switched_paperRho_sigma_split_bound {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hz : 1≤z)
    (hzN : ∀ I : Id, normI I ≠ z) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) ≤
      M / paperG ξ ⊤ z + paperSigmaThree htr hnm ξ hr hs x z + paperSigmaFour htr hnm ξ hr hs x z := by
  let x := σ r ξ*σ s ξ
  let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
  let Nu := principalNonunitMass htr hnm ξ hr hs x
  let Nc := nonprincipalCharMass htr hnm ξ hr hs x
  let B := selbergBigLevel ξ z
  let E (q : Id) := |switchedProgression htr hnm ξ hr hs x q-M/(phi q:ℝ)|
  have hErr : (∑ q∈B,weight 3 q * E q) ≤
      paperSigmaThree htr hnm ξ hr hs x z + paperSigmaFour htr hnm ξ hr hs x z := by
    rw [paperSigmaThree_eq,paperSigmaFour_eq,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun q hq => ?_)
    have h := switched_centered_char_bound htr hnm ξ hr hs hx hq
    calc
      _ ≤ weight 3 q*((Nu q+Nc q)/(phi q:ℝ)) :=
        mul_le_mul_of_nonneg_left h (by unfold weight; positivity)
      _ = _ := by ring
  exact (switched_paperRho_optimal_bound htr hnm ξ hr hs z hz hzN hx).trans
    ((add_le_add_right hErr (M / paperG ξ ⊤ z)).trans_eq (add_assoc _ _ _).symm)

theorem switched_paperRho_sigma_three_closed {r s : ℝ} (htr : r+s=1) (hnm : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (z : ℝ) (hz : 1≤z)
    (hzN : ∀ I : Id, normI I ≠ z) (hx : 1<σ r ξ*σ s ξ)
    (hz₁ : z≤(σ r ξ*σ s ξ)^(1/3:ℝ)) (hz₂ : z^2≤σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
    (∑ β ∈ switchedSet htr hnm ξ hr hs z, paperA₀ ξ x β) ≤
      M / paperG ξ ⊤ z + paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 +
      paperSigmaFour htr hnm ξ hr hs x z := by
  let x := σ r ξ*σ s ξ
  let M := ∑ β ∈ strictBox htr hnm hr hs, paperA₀ ξ x β
  exact (switched_paperRho_sigma_split_bound htr hnm ξ hr hs z hz hzN hx).trans
    (add_le_add_left (add_le_add_right (paper_sigma_three_bound htr hnm hr1 ξ hr hs hx hz₁ hz₂)
      (M/paperG ξ ⊤ z)) (paperSigmaFour htr hnm ξ hr hs x z))

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment HinzMitsuiUnweightedSector
open scoped Classical BigOperators Topology

set_option maxHeartbeats 1200000 in
noncomputable def switchPrincipalCap (r s : ℝ) (ξ : GZ) (x : ℝ) : ℝ :=
  ((1972/1000:ℝ)*paperSwitchSingularFactor ξ/(idealDensity r s*Real.log (r^2))) *
    (x/(Real.log x)^2)

set_option maxHeartbeats 1200000 in
theorem paperSwitchM_over_G_upper {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤x → ∀ a z : ℝ, a≤1/2000 → paperSwitchThreshold x a-1<z →
        paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z≤switchPrincipalCap r s ξ x := by
  let P := Real.log (r^2)
  have hP : 0<P := Real.log_pos (by nlinarith)
  let κ := idealDensity r s
  have hκ : 0<κ := switch_idealDensity_pos hn hr1
  let δ : ℝ := 1/10000
  have hδ : 0<δ := by norm_num [δ]
  let c : ℝ := 2497/10000
  have hc : 0<c := by norm_num [c]
  let e : ℝ := 49201/100000
  have he : 0<e := by norm_num [e]
  obtain ⟨A,hA,hBox⟩ := lambda_box_eventually_upper ht hn hr1 (div_pos hδ hP)
  obtain ⟨B,hB,hInv⟩ := paperG_inv_uniform_upper ht hn hr1 hc hδ
  obtain ⟨C,hC,hPair⟩ := paper_lemma_five_tight ht hn hr1
  let D := Real.exp (20000*Real.log 2)
  let X := max B (max C (max (A^3) D))
  refine ⟨X,hB.trans_le (le_max_left _ _),?_⟩
  intro ξ hr hs x hx a z ha hz
  have hBx : B≤x := (le_max_left _ _).trans hx
  have hCx : C≤x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hAx : A^3≤x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hDx : D≤x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx1 := hB.trans_le hBx
  have hx0 := zero_lt_one.trans hx1
  let L := Real.log x
  have hL : 0<L := Real.log_pos hx1
  have hξ0 : ξ≠0 := by rintro rfl; simp [σ] at hr
  have hN : normI (prin ξ)≤x := (norm_prin ht hn hr.le hs.le).le
  have hAA : A≤x^(1/3:ℝ) := by
    have h := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans hA) 3) hAx
      (show 0≤(1:ℝ)/3 by norm_num)
    rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans hA)] at h
    norm_num [Real.rpow_one] at h
    exact h
  have hUpper := paperSwitchM_le_pair_sum ht hn hr1 ξ hr hs hx1 hAA
    (fun hW hH harea _=>hBox hW hH harea)
  change paperSwitchM ht hn ξ hr hs≤(1/P+δ/P)*x*paperPairNormSum ξ x at hUpper
  have hM : paperSwitchM ht hn ξ hr hs≤((1+δ)/P)*x*(e/L) := by
    rw [add_div]
    exact hUpper.trans (mul_le_mul_of_nonneg_left (hPair x hCx ξ).le (by positivity))
  have hL0 : 20000*Real.log 2≤L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hDx
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hα : (999/4000:ℝ)≤1/4-a/2 := by linarith
  have hE : 2≤paperSwitchThreshold x a := by
    rw [←Real.exp_log (by norm_num : (0:ℝ)<2),paperSwitchThreshold,Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hα hL.le
    linarith only [h,hL0,h2]
  have hz1 : 1≤z := by linarith
  have hZ : c*L≤Real.log z := by
    have h := paperSwitchThreshold_repair_log hx0 hE hz
    have hh := mul_le_mul_of_nonneg_right hα hL.le
    dsimp [c]
    linarith only [h,hh,hL0]
  have hZ0 : 0<Real.log z := (mul_pos hc hL).trans_le hZ
  have hhInv := hInv x hBx ξ hξ0 hN z hz1 hZ
  let F := paperSwitchSingularFactor ξ
  have hF : 0<F := paperSwitchSingularFactor_pos ξ
  have hInv' : (paperG ξ ⊤ z)⁻¹≤(1+δ)*F/(κ*(c*L)) :=
    hhInv.trans (div_le_div_of_nonneg_left (by positivity) (mul_pos hκ (mul_pos hc hL))
      (mul_le_mul_of_nonneg_left hZ hκ.le))
  have hM0 := paperSwitchM_nonneg ht hn ξ hr hs hx1
  have hG0 := paperG_nonneg ξ ⊤ z
  rw [div_eq_mul_inv]
  calc
    _ ≤ ((1+δ)/P*x*(e/L))*((1+δ)*F/(κ*(c*L))) :=
      mul_le_mul hM hInv' (inv_nonneg.mpr hG0) (by positivity)
    _ = (((1+δ)^2*e/c)*F/(κ*P))*(x/L^2) := by ring
    _ ≤ _ := by
      have hh : (1+δ)^2*e/c≤(1972/1000:ℝ) := by norm_num [δ,e,c]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh hF.le) (mul_nonneg hκ.le hP.le)) (by positivity)

 

set_option maxHeartbeats 1200000 in
theorem switched_formula_thirteen_principal_cap {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr1 : 1<r) :
    ∃ X : ℝ, 1<X ∧ ∀ (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let x := σ r ξ*σ s ξ
      X≤x → ∀ a z : ℝ, 0≤a → a≤1/2000 → 1≤z → paperSwitchThreshold x a-1<z →
      z≤paperSwitchThreshold x a → (∀ I : Id, normI I≠z) →
      (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
        switchPrincipalCap r s ξ x + paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 +
          paperSigmaFour ht hn ξ hr hs x z := by
  obtain ⟨X,hX,hM⟩ := paperSwitchM_over_G_upper ht hn hr1
  refine ⟨X,hX,?_⟩
  intro ξ hr hs x hx a z ha ha' hz₁ hzₗ hzᵤ hzN
  have hx₁ := hX.trans_le hx
  have hz₃ := hzᵤ.trans (paperSwitchThreshold_lt_cube hx₁ ha).le
  have hz₂ := (paperSwitchThreshold_sq_le_sqrt hx₁.le ha (zero_le_one.trans hz₁) hzᵤ).2
  have hsqrt : Real.sqrt x≤x := Real.sqrt_le_self_iff.mpr (Or.inr hx₁.le)
  have h := switched_paperRho_sigma_three_closed ht hn hr1 ξ hr hs z hz₁ hzN hx₁ hz₃ (hz₂.trans hsqrt)
  have hMain := hM ξ hr hs hx a z ha' hzₗ
  change (∑ β∈switchedSet ht hn ξ hr hs z,paperA₀ ξ x β)≤
    paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z +
      paperSigmaThreeConstant*x^(9/10:ℝ)*(1+Real.log x)^5 + paperSigmaFour ht hn ξ hr hs x z at h
  change paperSwitchM ht hn ξ hr hs/paperG ξ ⊤ z≤switchPrincipalCap r s ξ x at hMain
  linarith only [h,hMain]

end GoldbachDot.HinzSwitch

end
