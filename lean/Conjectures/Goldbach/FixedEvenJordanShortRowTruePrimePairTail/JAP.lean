import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JScale
open Real Finset RootPrime JHarmonic
open scoped Classical
noncomputable section
namespace JT
variable {x : ℝ} {p q d l r N : ℕ} {s : Finset ℕ}

lemma avoid (hl : l∈pool (scale x)) (h0 : 16≤x) (he : q.Prime) (hu : x/4<q)
    (h : N=r+q) : ¬Nat.ModEq l r N := by
  have hv := (valid _ l hl).1
  have ht : l < q := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply lt_of_le_of_lt _ ((scale_cut h0).trans_lt hu)
    exact (Nat.cast_le.mpr (Nat.mem_primesLE.mp (mem_filter.mp hl).1).1).trans
      (Nat.floor_le (exp_pos _).le)
  intro hm
  have hd := (Nat.modEq_iff_dvd' (by omega : r≤N)).mp hm
  rw [show N-r=q by omega] at hd
  exact ht.ne ((Nat.prime_dvd_prime_iff_eq hv he).mp hd)

-- The residue implication from CoinRoot11/AP.
lemma res (h : d∣Nat.dist p q) : q % d = p % d := by
  rcases le_total p q with h'|h'
  · rw [Nat.dist_eq_sub_of_le h'] at h
    exact ((Nat.modEq_iff_dvd' h').mpr h).symm
  rw [Nat.dist_eq_sub_of_le_right h'] at h
  exact (Nat.modEq_iff_dvd' h').mpr h

def colset (x : ℝ) (p d : ℕ) := (A x).filter (fun q => d∣Nat.dist p q)

lemma place (hx : 16≤x) (hp : p∈A x) (hd : 0<d) (hu : (d:ℝ)≤√x) :
    ∃ N : ℕ, ∃ f : ℕ→ℕ, (∀ q∈colset x p d, N=d*f q+q) ∧
      (colset x p d).image f ⊆ Ico 0 (⌊3*x/d⌋₊+1) := by
  let N := p+d*(⌊x⌋₊/d+1)
  let f := fun q => (N-q)/d
  have hx0 : 0<x := by linarith
  have hu' : (d:ℝ)≤x := hu.trans (by nlinarith [sq_sqrt hx0.le,sqrt_nonneg x])
  have hn : (N:ℝ) ≤ 3*x := by
    have hl := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hv : N ≤ ⌊x⌋₊+⌊x⌋₊+d := by
      unfold N
      rw [Nat.mul_add,Nat.mul_one]
      have ho := Nat.div_add_mod ⌊x⌋₊ d
      omega
    apply le_trans (Nat.cast_le.mpr hv)
    push_cast
    linarith [Nat.floor_le hx0.le]
  have hq (q : ℕ) (h : q∈colset x p d) : N = d*f q+q := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    have h3 : q≤N := by
      have ha := (mem_Icc.mp (mem_filter.mp h1).1).2
      have hb := Nat.div_add_mod ⌊x⌋₊ d
      have hc := Nat.mod_lt ⌊x⌋₊ hd
      unfold N
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have h4 : Nat.ModEq d q N := Nat.modEq_add_modulus_mul_iff.mpr (res h2)
    unfold f
    rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' h3).mp h4)]
    omega
  refine ⟨N,f,hq,?_⟩
  intro r hr
  obtain ⟨q,h,rfl⟩ := mem_image.mp hr
  refine mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_of_le (Nat.le_floor ?_)⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd),mul_comm]
  apply le_trans _ hn
  exact_mod_cast (by have he := hq q h; omega : d*f q≤N)

lemma ap_main (hx : 16≤x) (hs : V s) (N : ℕ) :
    main (pool (scale x) \ s) (rate N (fun _ : Fin 1 => D s) (fun _ => 0))
      ≤ 32/scale x*(D s:ℝ)/(D s).totient := by
  apply le_trans _ (removed (scale_pos hx) hs)
  unfold main
  refine le_of_eq (prod_congr rfl fun p hp => ?_)
  unfold rate base
  split_ifs <;> norm_num

lemma ap (hx : 16≤x) (hp : p∈A x) (ht : s∈small x) :
    ((colset x p (D s)).card:ℝ) ≤ 66000*x/log x/((D s).totient:ℝ) := by
  have hs := (valid _).mono (mem_powerset.mp (mem_filter.mp ht).1)
  have hd := dpos hs
  have hu := (mem_filter.mp ht).2
  have h0 := Nat.cast_pos (α:=ℝ) |>.mpr hd
  have hf : (0:ℝ)<(D s).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have hx0 : 0<x := by linarith
  have hl := log_pos (show 1<x by linarith)
  obtain ⟨N,f,he,hb⟩ := place hx hp hd hu
  let T := pool (scale x) \ s
  have h1 : ∀ l∈T, ∀ i : Fin 1, ¬l∣D s := fun l h _ =>
    miss (valid _ l (mem_sdiff.mp h).1).1 hs (mem_sdiff.mp h).2
  have h2 : ∀ r ∈ (colset x p (D s)).image f, ∀ l∈T, ∀ _ : Fin 1,
      ¬ Nat.ModEq l (D s*r) N := by
    intro r hr l h _
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    obtain ⟨_,ha,hc⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact avoid (mem_sdiff.mp h).1 hx ha hc (he q hq)
  have hj := sieve (p:=fun _ : Fin 1 => D s) (t:=fun _ => 0) (T:=T) (scale_pos hx)
    sdiff_subset le_rfl (by decide) (fun _ _ => ⟨le_rfl,zero_le_one⟩) h1 hb h2
  have hi : Set.InjOn f (colset x p (D s)) := by
    intro a ha b hb h
    have h3 := he a ha
    rw [h] at h3
    exact Nat.add_left_cancel (h3.symm.trans (he b hb))
  simp only [test,sub_zero,prod_const_one,sum_const,nsmul_eq_mul,mul_one,card_image_of_injOn hi] at hj
  apply hj.trans
  have h3 : ((⌊3*x/D s⌋₊+1:ℕ):ℝ) ≤ 4*x/D s := by
    push_cast
    apply le_trans (add_le_add_left (Nat.floor_le (by positivity : (0:ℝ)≤3*x/D s)) 1)
    field_simp
    nlinarith [sq_sqrt hx0.le,sqrt_nonneg x]
  have he1 := scale_err hx 1 le_rfl (by decide)
  rw [pow_one] at he1
  have he2 : √x ≤ x/((D s).totient:ℝ) := by
    rw [le_div_iff₀ hf]
    apply le_trans (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (Nat.totient_le _)).trans hu) (sqrt_nonneg x))
    rw [mul_self_sqrt hx0.le]
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ap_main hx hs N) (by norm_num)) (Nat.cast_nonneg _))
    he1)
  have hy := scale_pos hx
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right h3 (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he2 (by norm_num)) hl.le))
  unfold scale
  field_simp
  norm_num

end JT
