import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearSmall
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearStart
import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearStop
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.IntegerTransform
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.PacketPhase

open Finset Filter

namespace BilateralAnchor.Linear

noncomputable def time (τ : ℝ) (q : ℕ) : ℝ := 2*Real.pi*τ/q

theorem time_global (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) (τ : ℝ), 0 < q →
      |τ| ≤ (Real.log N)^B * ((N:ℝ)/H N)^2 → |time τ q| ≤ (N:ℝ)^2 := by
  have hpow : ∀ᶠ N : ℕ in atTop, 8*(Real.log N)^B ≤ (H N:ℝ) := by
    have hb := ((Poly.const 8).mul (Poly.ceiling B)).radix_bound
    filter_upwards [hb,radix_grows.eventually_ge_atTop 2] with N hn ht
    have hs : radix N ≤ (H N:ℝ) := by
      have he : (radix N)^1000 = (N:ℝ)^(1/10:ℝ) := by
        unfold radix
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
        norm_num
      have hf := Nat.lt_floor_add_one ((N:ℝ)^(1/10:ℝ))
      change (N:ℝ)^(1/10:ℝ) < (H N:ℝ)+1 at hf
      have h₂ : (radix N)^2 ≤ (N:ℝ)^(1/10:ℝ) :=
        (pow_le_pow_right₀ (one_le_two.trans ht) (by decide : 2 ≤ 1000)).trans he.le
      nlinarith only [h₂,ht,hf]
    change ((8 * ⌈(Real.log N)^B⌉₊:ℕ):ℝ) ≤ radix N at hn
    push_cast at hn
    exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num : (0:ℝ) ≤ 8)).trans
      (hn.trans hs)
  filter_upwards [hpow,eventually_height] with N hb hh
  intro q τ hq hτ
  have hp : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hv : (1:ℝ) ≤ H N := by exact_mod_cast hh.2.2
  have hh' := zero_lt_one.trans_le hv
  unfold time
  rw [abs_div,Nat.abs_cast,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  calc
    _ ≤ 2*Real.pi*|τ| := div_le_self (by positivity) hp
    _ ≤ 8*((Real.log N)^B*((N:ℝ)/H N)^2) :=
      mul_le_mul (by linarith [Real.pi_lt_four]) hτ (abs_nonneg _) (by norm_num)
    _ = 8*(Real.log N)^B * ((N:ℝ)/H N)^2 := by ring
    _ ≤ (H N:ℝ)^2 * ((N:ℝ)/H N)^2 := mul_le_mul_of_nonneg_right
      (hb.trans (le_self_pow₀ hv (by decide : 2 ≠ 0))) (sq_nonneg _)
    _ = _ := by field_simp

private theorem time_point {q : ℕ} {τ α n Z V : ℝ} (hq : 0 < q) (hn : 0 < n)
    (ht : |time τ q| ≤ n*Z) (he : Near (q*α-τ/n) V) :
    ‖q • (α : Farey.Arc)‖ ≤ V+q*Z := by
  have h₁ : |τ| ≤ q * (n*Z) := by
    calc
      _ ≤ 2*Real.pi*|τ| := le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
      _ = q*|time τ q| := by
        rw [time,abs_div,Nat.abs_cast,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  have h₂ : |τ/n| ≤ q*Z := by
    rw [abs_div,abs_of_pos hn,div_le_iff₀ hn]
    linarith only [h₁]
  obtain ⟨z,hz⟩ := he
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,AddCircle.norm_eq,inv_one,one_mul,mul_one]
  refine (round_le _ z).trans ?_
  rw [show q*α-z = (q*α-τ/n-z)+τ/n by ring]
  exact (abs_add_le _ _).trans (add_le_add hz h₂)

theorem time_small (B A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (x l u q : ℕ) (α τ : ℝ), x ∈ Icc (N/5) (4*N/5) →
      x ≤ l → l < u → 0 < q → (q:ℝ) ≤ (Real.log N)^B →
      (∀ n ∈ Ioc l u, Near (q*α-τ/n) ((Real.log N)^B/H N)) →
      |time τ q| ≤ (N:ℝ)/H N*(Real.log N)^A →
      ¬ Farey.far N (H N) (A+B+2) (α : Farey.Arc) := by
  filter_upwards [log_grows.eventually_ge_atTop 4,eventually_height] with N hl hh
  intro x l u q α τ hx hxl hlu hq hq' he ht hf
  change 4 ≤ Real.log N at hl
  have hl' : 1 ≤ Real.log N := by linarith
  have hn : N ≤ 5*u := by have := (mem_Icc.mp hx).1; omega
  have hp : 0 < (H N:ℝ) := Nat.cast_pos.mpr hh.2.2
  have hn' : (N:ℝ) ≤ 5*u := by exact_mod_cast hn
  have h₁ : |time τ q| ≤ u * (5*(Real.log N)^A/H N) := by
    refine ht.trans ?_
    field_simp
    linarith only [hn']
  have h₂ := time_point hq (show 0 < (u:ℝ) by exact_mod_cast (show 0 < u by omega))
    h₁ (he u (mem_Ioc.mpr ⟨hlu,le_rfl⟩))
  have h₃ : (Real.log N)^B ≤ (Real.log N)^(A+B) := pow_le_pow_right₀ hl' (by omega)
  have h₄ : (q:ℝ) ≤ (Real.log N)^(A+B+2) :=
    hq'.trans (pow_le_pow_right₀ hl' (by omega))
  refine (hf q (mem_Icc.mpr ⟨hq,Nat.le_floor h₄⟩)).not_ge (h₂.trans ?_)
  have h₅ : (q:ℝ)*5*(Real.log N)^A ≤ 5*(Real.log N)^(A+B) := by
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_right hq' (pow_nonneg (zero_le_one.trans hl') A)]
  rw [← mul_div_assoc,← add_div,pow_add _ (A+B)]
  apply div_le_div_of_nonneg_right _ hp.le
  linarith only [h₃,h₅,mul_le_mul_of_nonneg_right
    (show 6 ≤ (Real.log N)^2 by nlinarith only [hl]) (pow_nonneg (zero_le_one.trans hl') (A+B))]

end BilateralAnchor.Linear

namespace BilateralAnchor.Linear

noncomputable def drift (α τ : ℝ) (q n : ℕ) : ℝ := n*α-τ*Real.log n/q

theorem wave_variation (x y E : ℝ) (h : Near (x-y) E) :
    ‖wave x-wave y‖ ≤ 8*E := by
  obtain ⟨z,hz⟩ := h
  let r := x-y-z
  have he : wave x = wave r * wave y := by
    calc
      _ = wave ((r+y)+z) := by unfold r; congr 1; ring
      _ = _ := by rw [wave_add,wave_int,mul_one,wave_add]
  rw [he,← sub_one_mul,norm_mul,norm_wave,mul_one]
  have hw : wave r = Complex.exp (Complex.I * ((2*Real.pi*r:ℝ):ℂ)) := by
    unfold wave
    push_cast
    ring_nf
  rw [hw]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact mul_le_mul (by linarith [Real.pi_lt_four]) hz (abs_nonneg _) (by norm_num)

theorem log_increment (n q : ℝ) (hn : 0 < n) (hq : 0 < q) :
    |1/n - (Real.log (n+q)-Real.log n)/q| ≤ q/n^2 := by
  have hu := Real.log_le_sub_one_of_pos (show 0 < (n+q)/n by positivity)
  have hl := Real.one_sub_inv_le_log_of_pos (show 0 < (n+q)/n by positivity)
  rw [Real.log_div (by positivity) hn.ne',inv_div] at hl
  rw [Real.log_div (by positivity) hn.ne'] at hu
  have hu' : (Real.log (n+q)-Real.log n)/q ≤ 1/n := by
    apply (div_le_iff₀ hq).mpr
    exact hu.trans_eq (by field_simp; ring)
  have hl' : 1/(n+q) ≤ (Real.log (n+q)-Real.log n)/q := by
    apply (le_div_iff₀ hq).mpr
    exact le_trans (le_of_eq (by field_simp; ring)) hl
  rw [abs_of_nonneg (sub_nonneg.mpr hu')]
  calc
    _ ≤ 1/n-1/(n+q) := sub_le_sub_left hl' _
    _ = q/(n*(n+q)) := by field_simp; ring
    _ ≤ _ := by rw [sq]; gcongr; linarith

private theorem arch_error (N H Y n q τ : ℝ) (hN : 0 ≤ N) (hH : 1 ≤ H)
    (hY : 1 ≤ Y) (hn : 0 < n) (hm : N ≤ 5*n) (hq : 0 < q) (hQ : q ≤ Y)
    (ht : |τ| ≤ Y*(N/H)^2) :
    |τ * (1/n - (Real.log (n+q)-Real.log n)/q)| ≤ 25*Y^2/H := by
  rw [abs_mul]
  have hp := zero_lt_one.trans_le hH
  calc
    _ ≤ Y*(N/H)^2 * (q/n^2) :=
      mul_le_mul ht (log_increment n q hn hq) (abs_nonneg _) (by positivity)
    _ ≤ Y*((5*n)/H)^2 * (Y/n^2) := by gcongr
    _ = 25*Y^2/H^2 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hp
      (le_self_pow₀ hH (by decide : 2 ≠ 0))

theorem drift_bound (N H n q : ℕ) (α τ Y : ℝ) (hH : 1 ≤ H) (hY : 1 ≤ Y)
    (hm : N ≤ 5*n) (hn : 0 < n) (hq : 0 < q) (hQ : (q:ℝ) ≤ Y)
    (ht : |τ| ≤ Y*((N:ℝ)/H)^2) (he : Near (q*α-τ/n) (Y/H)) :
    ‖wave (drift α τ q n)-wave (drift α τ q (n+q))‖ ≤ 208 * Y^2/H := by
  have h₀ := arch_error N H Y n q τ (by positivity) (by exact_mod_cast hH) hY
    (by positivity) (by exact_mod_cast hm) (by positivity) hQ ht
  have h₁ : Near (drift α τ q (n+q)-drift α τ q n) (Y/H + 25*Y^2/H) := by
    convert he.add (Near.of_abs h₀) using 1
    unfold drift
    push_cast
    ring
  rw [norm_sub_rev]
  refine (wave_variation _ _ _ h₁).trans ?_
  have h₂ : Y/H ≤ Y^2/H := div_le_div_of_nonneg_right
    (le_self_pow₀ hY (by decide : 2 ≠ 0)) (by positivity)
  rw [mul_div_assoc,mul_div_assoc]
  linarith only [h₂]

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

private theorem spacing {j n d : ℕ} (h : j < n) (he : j % d = n % d) : j+d ≤ n := by
  have hd : d ∣ n-j := (Nat.modEq_iff_dvd' h.le).mp he
  have := Nat.le_of_dvd (by omega : 0 < n-j) hd
  omega

/-- Summation by parts along progressions, with a common bound on the
increments of an arbitrary complex weight. -/
theorem progressions (l u q : ℕ) (f g : ℕ → ℂ) (D M : ℝ) (hq : 0 < q) (hd : 0 ≤ D) (hm : 0 ≤ M)
    (hf : ∀ v ∈ Ioc l u, ‖∑ n ∈ Ioc l v with n % q = v % q, f n‖ ≤ M)
    (hg : ∀ v, ‖g v‖ ≤ 1) (hv : ∀ v ∈ Ioc l u, ‖g v - g (v+q)‖ ≤ D) :
    ‖∑ n ∈ Ioc l u, f n*g n‖ ≤ (q + ((u-l:ℕ):ℝ)*D)*M := by
  let A := Ioc l u
  let U := A.filter fun n => n+q ≤ u
  let W := A.filter fun n => ¬ n+q ≤ u
  let V := A.filter fun n => l+q < n
  let S n := ∑ j ∈ Ioc l n with j % q = n % q, f j
  let P n := ∑ j ∈ Ioo l n with j % q = n % q, f j
  have h₁ (n : ℕ) (hn : n ∈ A) : S n = f n + P n := by
    have he : Ioc l n = insert n (Ioo l n) := by
      ext j
      rw [mem_Ioc,mem_insert,mem_Ioo]
      have := (mem_Ioc.mp hn).1
      omega
    unfold S P
    rw [he,filter_insert,ite_eq_left rfl,sum_insert (by simp)]
  have h₂ (n : ℕ) : P (n+q) = S n := by
    unfold P S
    refine sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [mem_filter,mem_Ioo,mem_Ioc,Nat.add_mod_right]
    constructor
    · rintro ⟨⟨hl,hu⟩,he⟩
      have := spacing hu (show j % q = (n+q) % q by simpa using he)
      exact ⟨⟨hl,by omega⟩,he⟩
    · rintro ⟨⟨hl,hu⟩,he⟩
      exact ⟨⟨hl,by omega⟩,he⟩
  have h₃ : (∑ n ∈ A, P n*g n) = ∑ n ∈ U, S n*g (n+q) := by
    rw [← sum_subset (show V ⊆ A from filter_subset _ _) (by
      intro n hn hv
      have hnv : ¬l+q < n := fun h => hv (mem_filter.mpr ⟨hn,h⟩)
      have hzero : P n = 0 := by
        refine sum_eq_zero fun j hj => ?_
        obtain ⟨hj',he⟩ := mem_filter.mp hj
        obtain ⟨hj₁,hj₂⟩ := mem_Ioo.mp hj'
        have := spacing hj₂ he
        omega
      rw [hzero,zero_mul])]
    symm
    refine sum_bij' (fun n _ => n+q) (fun n _ => n-q) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn',he⟩ := mem_filter.mp hn
      obtain ⟨h₀,_⟩ := mem_Ioc.mp hn'
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,he⟩,by omega⟩
    · intro n hn
      obtain ⟨hn',he⟩ := mem_filter.mp hn
      obtain ⟨_,h₀⟩ := mem_Ioc.mp hn'
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
    · exact fun _ _ => Nat.add_sub_cancel ..
    · exact fun n hn => Nat.sub_add_cancel (by have := (mem_filter.mp hn).2; omega)
    · exact fun n _ => by rw [h₂]
  have he : (∑ n ∈ A, f n*g n) =
      (∑ n ∈ W, S n*g n) + ∑ n ∈ U, S n*(g n-g (n+q)) := by
    have hsum : (∑ n ∈ A, S n*g n) =
        (∑ n ∈ A, f n*g n) + (∑ n ∈ A, P n*g n) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun n hn => by rw [h₁ n hn,add_mul]
    have hs : (∑ n ∈ U, S n*g n) + (∑ n ∈ W, S n*g n) = ∑ n ∈ A, S n*g n :=
      sum_filter_add_sum_filter_not .. 
    simp only [mul_sub,sum_sub_distrib]
    rw [← h₃,add_comm,sub_add_eq_add_sub,hs,hsum,add_sub_cancel_right]
  have hW : W.card ≤ q := by
    have hs : W ⊆ Ioc (u-q) u := by
      intro n hn
      obtain ⟨hn',he⟩ := mem_filter.mp hn
      obtain ⟨h₀,h₁⟩ := mem_Ioc.mp hn'
      exact mem_Ioc.mpr ⟨by omega,h₁⟩
    refine (card_le_card hs).trans ?_
    rw [Nat.card_Ioc]
    omega
  have hU : U.card ≤ u-l := (card_le_card (show U ⊆ A from filter_subset _ _)).trans
    (Nat.card_Ioc _ _).le
  rw [he,add_mul,mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ W, M := sum_le_sum fun n hn => by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hg n)).trans (hf n (mem_filter.mp hn).1)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ U, D*M := sum_le_sum fun n hn => by
        have hn' := (mem_filter.mp hn).1
        rw [norm_mul,mul_comm]
        exact mul_le_mul (hv n hn') (hf n hn') (norm_nonneg _) hd
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

theorem project (S : Finset ℕ) (f : ℕ → ℂ) (a q : ℕ) (M : ℝ)
    (hq : 0 < q) (hf : ∀ n ∈ S, ¬ n.Coprime q → f n = 0)
    (h : ∀ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, f n*χ (n:ZMod q)‖ ≤ M) :
    ‖∑ n ∈ S with n % q = a % q, f n‖ ≤ M := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  by_cases hu : IsUnit (a:ZMod q)
  · have he : (∑ χ : DirichletCharacter ℂ q, χ (a:ZMod q)⁻¹ *
        ∑ n ∈ S, f n * χ (n:ZMod q)) =
        (∑ n ∈ S with n % q = a % q, f n)*(q.totient:ℂ) := by
      simp only [mul_sum]
      rw [sum_comm,sum_filter,sum_mul]
      refine sum_congr rfl ?_
      intro v _
      have hw (χ : DirichletCharacter ℂ q) :
          χ (a:ZMod q)⁻¹ * (f v * χ (v:ZMod q)) =
            f v * (χ (a:ZMod q)⁻¹ * χ (v:ZMod q)) := mul_left_comm _ _ _
      simp_rw [hw]
      rw [← mul_sum,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
      simp only [ZMod.natCast_eq_natCast_iff', eq_comm (a := a % q)]
      split_ifs <;> simp
    have hc : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
      rw [card_univ,← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    have hp : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    apply le_of_mul_le_mul_right _ hp
    rw [← Complex.norm_natCast,← norm_mul,← he]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ M ?_).trans_eq ?_)
    · intro χ _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h χ)
    · rw [hc,nsmul_eq_mul,Complex.norm_natCast,mul_comm]
  · rw [sum_eq_zero,norm_zero]
    · exact (norm_nonneg _).trans (h 1)
    · intro n hn
      obtain ⟨hn',hm⟩ := mem_filter.mp hn
      have hx := (ZMod.natCast_eq_natCast_iff' ..).mpr hm
      exact hf n hn' (fun h => hu (hx ▸ (ZMod.isUnit_iff_coprime n q).mpr h))

theorem signed_zero {N n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hs : q ≤ specV N) (h : ¬ n.Coprime q) : specSigned N n = 0 := by
  obtain ⟨p,hp,hd,hq'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hx : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩
  exact ite_eq_right (fun e => (e p hx).not_ge ((Nat.le_of_dvd hq hq').trans hs))

end BilateralAnchor.Linear

open Finset Filter

namespace BilateralAnchor.Linear

theorem wave_decomp (n q : ℕ) (α τ : ℝ) :
    Mellin.phase (time τ q) n * wave (drift α τ q n) = wave (n*α) := by
  have h : Mellin.phase (time τ q) n = wave (τ*Real.log n/q) := by
    unfold Mellin.phase time wave
    push_cast
    ring_nf
  rw [h,← wave_add,drift,add_sub_cancel]

theorem signed_twisted (N x l u q : ℕ) (α τ Y M : ℝ) (hH : 1 ≤ H N)
    (hx : N/5 ≤ x) (hl : x ≤ l) (hq : 0 < q) (hQ : (q:ℝ) ≤ Y)
    (hs : q ≤ specV N) (hY : 1 ≤ Y) (hM : 0 ≤ M)
    (ht : |τ| ≤ Y*((N:ℝ)/H N)^2)
    (he : ∀ n ∈ Ioc l u, Near (q*α-τ/n) (Y/H N))
    (h : ∀ v ∈ Ioc l u, ∀ χ : DirichletCharacter ℂ q,
      ‖∑ n ∈ Ioc l v, (specSigned N n:ℂ)*Cost.twist χ (time τ q) n‖ ≤ M) :
    ‖intervalSum (Ioc l u) α (specSigned N)‖ ≤
      (q+((u-l:ℕ):ℝ)*(208*Y^2 / H N)) * M := by
  let f (n : ℕ) := (specSigned N n:ℂ)*Mellin.phase (time τ q) n
  let g (n : ℕ) := wave (drift α τ q n)
  have heq : intervalSum (Ioc l u) α (specSigned N) = ∑ n ∈ Ioc l u, f n*g n := by
    unfold intervalSum f g
    exact sum_congr rfl fun n _ => by rw [mul_assoc,wave_decomp]
  rw [heq]
  refine progressions l u q f g _ M hq (by positivity) hM ?_ (fun v => (norm_wave _).le) ?_
  · intro v hv
    refine project (Ioc l v) f v q M hq ?_ ?_
    · intro n hn hnc
      have := (mem_Ioc.mp hn).1
      simp only [f,signed_zero (show 0 < n by omega) hq hs hnc,Complex.ofReal_zero,zero_mul]
    · intro χ
      refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (h v hv χ)
      intro n _
      unfold f Cost.twist
      ring
  · intro v hv
    have := (mem_Ioc.mp hv).1
    exact drift_bound N (H N) v q α τ Y hH hY (by omega) (by omega) hq hQ ht (he v hv)

private theorem twist_compress (B : ℕ) (q H L X : ℝ) (hx : 1000 ≤ X)
    (hh : 0 < H) (hq : q ≤ X^B) (hl : L ≤ 1100*H) :
    (q + L*(208*(X^B)^2 / H)) * (H/X^(2*B+3)) < H/X := by
  have hx' : 1 ≤ X := by linarith
  have hx₀ := zero_lt_one.trans_le hx'
  calc
    _ ≤ ((X^B)^2 + 1100*H*(208*(X^B)^2 / H)) * (H/X^(2*B+3)) := by
      have hy := hq.trans (le_self_pow₀ (one_le_pow₀ (n := B) hx') (by decide : 2 ≠ 0))
      gcongr
    _ < _ := by
      rw [show 2*B+3 = B*2+3 by omega,pow_add,pow_mul]
      field_simp
      nlinarith only [hx]

theorem twist_peak (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (x l u q : ℕ) (α τ : ℝ), x ∈ Icc (N/5) (4*N/5) →
      x ≤ l → l ≤ u → u ≤ x+1100*H N → 0 < q → (q:ℝ) ≤ (Real.log N)^B →
      |τ| ≤ (Real.log N)^B*((N:ℝ)/H N)^2 →
      (∀ n ∈ Ioc l u, Near (q*α-τ/n) ((Real.log N)^B/H N)) →
      (H N:ℝ)/Real.log N ≤ ‖intervalSum (Ioc l u) α (specSigned N)‖ →
      ∃ v ∈ Ioc l u, ∃ χ : DirichletCharacter ℂ q, (H N:ℝ)/(Real.log N)^(2*B+3) ≤
        ‖∑ n ∈ Ioc l v, (specSigned N n:ℂ)*Cost.twist χ (time τ q) n‖ := by
  filter_upwards [log_grows.eventually_ge_atTop 1000,eventually_height,
    (Poly.ceiling B).radix_bound] with N hX hh hr
  intro x l u q α τ hx hl _ hu hq hQ ht he hp
  change 1000 ≤ Real.log N at hX
  have hx' : 1 ≤ Real.log N := by linarith
  have hH : 0 < (H N:ℝ) := Nat.cast_pos.mpr hh.2.2
  have hs : q ≤ specV N := by
    refine Nat.le_floor (hQ.trans ((Nat.le_ceil _).trans (hr.trans ?_)))
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from
      one_le_two.trans hh.2.1)) (by norm_num)
  by_contra! h
  have hb := signed_twisted N x l u q α τ ((Real.log N)^B) ((H N:ℝ)/(Real.log N)^(2*B+3))
    hh.2.2 (mem_Icc.mp hx).1 hl hq hQ hs (one_le_pow₀ hx') (by positivity)
    ht he (fun v hv χ => (h v hv χ).le)
  have hu' : ((u-l:ℕ):ℝ) ≤ 1100*H N := by exact_mod_cast (show u-l ≤ 1100*H N by omega)
  exact (twist_compress B _ _ _ _ hX hH hQ hu').not_ge (hp.trans hb)

end BilateralAnchor.Linear

open Filter Finset

namespace BilateralAnchor.Cost

def signedMinor : Prop :=
  ∃ B : ℕ, ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
    (S.card:ℝ) ≤ (N:ℝ)/Real.log N ∧
    ∀ x ∈ Icc (N/4) (3*N/4), x ∉ S →
    ∀ l u : ℕ, x ≤ l → l ≤ u → u ≤ x+1050*H N →
    ∀ α : ℝ, Farey.far N (H N) B (α : Farey.Arc) →
      ‖Linear.intervalSum (Ioc l u) α (specSigned N)‖ ≤ (H N:ℝ)/Real.log N

end BilateralAnchor.Cost
