import Mathlib
import Conjectures.Goldbach.BourgainGaraev2014ModularInverseEnergy
import Conjectures.Goldbach.FouvryMichel1998TypeIiModularInverseBilinear
import Conjectures.Goldbach.VinogradovThreePrimes
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.BilinearCutoff

namespace FMPrime
open Finset

lemma fourth_weighted {ι : Type*} (s : Finset ι) (r v : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, r i*v i)^4 ≤ (∑ i ∈ s, r i)^2 *
      (∑ i ∈ s, r i^2)*(∑ i ∈ s, v i^4) := by
  have h1 := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (r i))
    (fun i => Real.sqrt (r i)*v i)
  have h2 := sum_mul_sq_le_sq_mul_sq s r (fun i => v i^2)
  have e1 : (∑ i ∈ s, Real.sqrt (r i)*(Real.sqrt (r i)*v i)) = ∑ i ∈ s, r i*v i := by
    apply sum_congr rfl
    intro i hi
    rw [← mul_assoc,Real.mul_self_sqrt (hr i hi)]
  have e2 : (∑ i ∈ s, Real.sqrt (r i)^2) = ∑ i ∈ s, r i := by
    exact sum_congr rfl (fun i hi => Real.sq_sqrt (hr i hi))
  have e3 : (∑ i ∈ s, (Real.sqrt (r i)*v i)^2) = ∑ i ∈ s, r i*v i^2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hr i hi)]
  rw [e1,e2,e3] at h1
  have hh := pow_le_pow_left₀ (sq_nonneg _) h1 2
  rw [mul_pow] at hh
  have e4 (i) : (v i^2)^2 = v i^4 := by ring
  simp_rw [e4] at h2
  calc _ = ((∑ i ∈ s, r i*v i)^2)^2 := by ring
       _ ≤ _ := hh
       _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

end FMPrime

namespace FMPrime
open Finset
variable {p : ℕ} [NeZero p]

lemma conj_char (x : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change (starRingEnd ℂ) (ZMod.toCircle x : ℂ) = (ZMod.toCircle (-x) : ℂ)
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

lemma orth (x : ZMod p) :
    ∑ t : ZMod p, ZMod.stdAddChar (x*t) = if x=0 then (p:ℂ) else 0 := by
  split_ifs with h
  · simp [h, AddChar.map_zero_eq_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

noncomputable def wave (b : ZMod p → ℝ) (t : ZMod p) : ℂ :=
  ∑ d : ZMod p, (b d : ℂ)*ZMod.stdAddChar (d*t)

lemma parseval_grid (b : ZMod p → ℝ) :
    ∑ t : ZMod p, ‖wave b t‖^2 = (p:ℝ)*∑ d : ZMod p, (b d)^2 := by
  apply Complex.ofReal_injective
  push_cast
  have one (t : ZMod p) : ((‖wave b t‖:ℝ):ℂ)^2 =
      ∑ i : ZMod p, ∑ j : ZMod p, ((b i:ℂ)*(b j:ℂ))*ZMod.stdAddChar ((i-j)*t) := by
    rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
    simp only [wave,map_sum,map_mul,Complex.conj_ofReal,conj_char,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  simp_rw [one]
  rw [sum_comm]
  apply Eq.trans _ (mul_sum ..).symm
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [← mul_sum,orth, mul_ite, mul_zero,sub_eq_zero]
  simp [pow_two,mul_comm,mul_left_comm,mul_assoc]

noncomputable def mass (s : Finset ℕ) (u : ℕ → ZMod p) (d : ZMod p) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, if u i-u j=d then 1 else 0

lemma collect {R : Type*} [Ring R] (s : Finset ℕ) (u : ℕ → ZMod p) (g : ZMod p → R) :
    ∑ i ∈ s, ∑ j ∈ s, g (u i-u j) =
    ∑ d : ZMod p, (∑ i ∈ s, ∑ j ∈ s, if u i-u j=d then (1:R) else 0)*g d := by
  classical
  symm
  simp_rw [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  simp

noncomputable def raw (s : Finset ℕ) (u : ℕ → ZMod p) (t : ZMod p) :=
  ∑ m ∈ s, ZMod.stdAddChar (u m*t)

lemma square_raw (s : Finset ℕ) (u : ℕ → ZMod p) (t : ZMod p) :
    ((‖raw s u t‖^2 : ℝ):ℂ) = wave (mass s u) t := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp only [raw,map_sum,conj_char,sum_mul,mul_sum,← AddChar.map_add_eq_mul,← sub_mul,← sub_eq_add_neg]
  rw [sum_comm]
  rw [collect s u (fun d => ZMod.stdAddChar (d*t))]
  simp [wave,mass,apply_ite Complex.ofReal]

lemma fourth_raw (s : Finset ℕ) (u : ℕ → ZMod p) :
    ∑ t : ZMod p, ‖raw s u t‖^4 = (p:ℝ)*∑ d : ZMod p, mass s u d ^2 := by
  rw [← parseval_grid]
  apply sum_congr rfl; intro t _
  rw [← square_raw,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  ring
end FMPrime

namespace FMPrime
open Finset
variable {p : ℕ} [NeZero p]

def quads (s : Finset ℕ) (u : ℕ → ZMod p) :=
  ((s ×ˢ s) ×ˢ (s ×ˢ s)).filter (fun x => u x.1.1-u x.1.2 = u x.2.1-u x.2.2)

lemma energy_card (s : Finset ℕ) (u : ℕ → ZMod p) :
    ∑ d : ZMod p, mass s u d ^2 = ((quads s u).card : ℝ) := by
  classical
  have h := collect s u (mass s u)
  change _ = ∑ d : ZMod p, mass s u d * mass s u d at h
  simp only [pow_two, ← h]
  unfold quads
  rw [← sum_boole]
  simp only [sum_product, mass]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  by_cases hh : u i-u j = u k-u l <;> simp [hh, eq_comm]

lemma embed_count (s : Finset ℕ) (u : ℕ → ZMod p) {K : ℕ}
    (v : Fin K → ℕ) (idx : ℕ → Fin K) (hinj : Set.InjOn idx (↑s : Set ℕ))
    (c : ZMod p) (hc : IsUnit c) (hu : ∀ i ∈ s, u i = c*(v (idx i) : ZMod p)) :
    (quads s u).card ≤ (univ.filter (fun f : Fin 4 → Fin K =>
      (v (f 0)+v (f 1)) % p = (v (f 2)+v (f 3)) % p)).card := by
  classical
  let F (x : (ℕ × ℕ) × (ℕ × ℕ)) : Fin 4 → Fin K :=
    ![idx x.1.1,idx x.2.2,idx x.2.1,idx x.1.2]
  apply card_le_card_of_injOn F
  · intro x hx
    have hh : (x.1.1 ∈ s ∧ x.1.2 ∈ s) ∧ x.2.1 ∈ s ∧ x.2.2 ∈ s := by
      simpa only [mem_product] using (mem_filter.mp hx).1
    rcases hh with ⟨⟨h1,h2⟩,h3,h4⟩
    have hd : u x.1.1-u x.1.2 = u x.2.1-u x.2.2 := (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    change Nat.ModEq p (v (idx x.1.1)+v (idx x.2.2)) (v (idx x.2.1)+v (idx x.1.2))
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [hu _ h1,hu _ h2,hu _ h3,hu _ h4, ← mul_sub, ← mul_sub] at hd
    have he := hc.mul_left_cancel hd
    linear_combination he
  · intro x hx y hy he
    have mem (z) (hz : z ∈ quads s u) : (z.1.1 ∈ s ∧ z.1.2 ∈ s) ∧ z.2.1 ∈ s ∧ z.2.2 ∈ s := by
      simpa only [mem_product] using (mem_filter.mp hz).1
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mem x hx
    obtain ⟨⟨k1,k2⟩,k3,k4⟩ := mem y hy
    exact Prod.ext (Prod.ext (hinj h1 k1 (congrFun he 0)) (hinj h2 k2 (congrFun he 3)))
      (Prod.ext (hinj h3 k3 (congrFun he 2)) (hinj h4 k4 (congrFun he 1)))
end FMPrime

namespace FMPrime
open Finset
def valInv (p k : ℕ) := (k : ZMod p)⁻¹.val

lemma interval_energy {p : ℕ} [Fact p.Prime] {s : Finset ℕ} {M K : ℕ} (hK : 0<K)
    (hM : s ⊆ Ioc M (M+K)) (c : ZMod p) (hc : IsUnit c) :
    ∑ d : ZMod p, mass s (fun m => c*(m : ZMod p)⁻¹) d^2 ≤
      ((univ.filter (fun f : Fin 4 → Fin K =>
        (valInv p (M+1+(f 0).val) + valInv p (M+1+(f 1).val)) % p =
        (valInv p (M+1+(f 2).val) + valInv p (M+1+(f 3).val)) % p)).card : ℝ) := by
  letI : NeZero K := ⟨hK.ne'⟩
  let idx (m : ℕ) := Fin.ofNat K (m-(M+1))
  have rep (m) (hm : m ∈ s) : M+1+(idx m).val=m := by
    have ⟨h1,h2⟩ := mem_Ioc.mp (hM hm)
    have ht : m-(M+1) < K := by omega
    simp only [idx,Fin.val_ofNat,Nat.mod_eq_of_lt ht]
    omega
  rw [energy_card]
  exact_mod_cast embed_count s _ (fun j : Fin K => (((M+1+j.val:ℕ):ZMod p)⁻¹.val)) idx
    (fun i hi j hj he => (rep i hi).symm.trans ((congrArg (fun k : Fin K => M+1+k.val) he).trans (rep j hj)))
    c hc (by intro i hi; rw [rep i hi,ZMod.natCast_zmod_val])

end FMPrime

namespace FMPrime
open Finset

lemma energy_bound (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (p M K : ℕ) [Fact p.Prime], 3 ≤ p → 0 < K → M+K ≤ p-1 →
    ∀ s ⊆ Ioc M (M+K), ∀ c : ZMod p, IsUnit c →
    ∑ d : ZMod p, mass s (fun m => c*(m:ZMod p)⁻¹) d ^ 2 ≤
      C*(p:ℝ)^ε * ((K:ℝ)^(7/2:ℝ)*(p:ℝ)^(-(1/2:ℝ))+(K:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.BourgainGaraev2014ModularInverseEnergy ε hε
  refine ⟨C,hC,?_⟩
  intro p M K hp hp3 hK hMK s hs c hc
  have hh := h p M K hp3 hp.out hK hMK
  dsimp only at hh
  have hcard : (Icc (M+1) (M+K)).card = K := by rw [Nat.card_Icc]; omega
  rw [hcard,div_self (by positivity : (K:ℝ) ≠ 0), mul_one] at hh
  apply (interval_energy hK hs c hc).trans
  convert hh using 1
  congr 1
  apply congrArg Finset.card
  ext f
  simp [valInv]

end FMPrime

namespace FMPrime
open Real

lemma two_energy {p M N : ℝ} (hp : 1 ≤ p) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hM : M ≤ p^(2/3:ℝ)) (hN : N ≤ p^(2/3:ℝ)) (hMN : M*N ≤ p) :
    (M^(7/2:ℝ)*p^(-(1/2:ℝ))+M^2)*(N^(7/2:ℝ)*p^(-(1/2:ℝ))+N^2) ≤
      4*(M*N)^2*p^(1/2:ℝ) := by
  have hp0 : 0 < p := by linarith
  let P := p^(1/2:ℝ)
  have hP : 1 ≤ P := Real.one_le_rpow hp (by norm_num)
  have hP0 : 0 < P := by linarith
  have hP2 : P^2 = p := by dsimp [P]; rw [← Real.rpow_mul_natCast hp0.le]; norm_num
  have hthree (x : ℝ) (hx : 0 ≤ x) (hxp : x ≤ p^(2/3:ℝ)) : x^(3/2:ℝ) ≤ p := by
    calc _ ≤ (p^(2/3:ℝ))^(3/2:ℝ) := Real.rpow_le_rpow hx hxp (by norm_num)
         _ = _ := by rw [← Real.rpow_mul hp0.le]; norm_num
  have hmn : M^(3/2:ℝ)*N^(3/2:ℝ) ≤ p*P := by
    rw [← Real.mul_rpow hm hn]
    calc _ ≤ p^(3/2:ℝ) := Real.rpow_le_rpow (mul_nonneg hm hn) hMN (by norm_num)
         _ = _ := by dsimp [P]; conv_rhs => lhs; rw [← Real.rpow_one p]
                     rw [← Real.rpow_add hp0]; norm_num
  have fact (x : ℝ) (hx : 0 ≤ x) : x^(7/2:ℝ) = x^2*x^(3/2:ℝ) := by
    rw [← Real.rpow_two,← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
    norm_num
  rw [fact M hm,fact N hn,Real.rpow_neg hp0.le]
  change (M^2*M^(3/2:ℝ)*P⁻¹+M^2)*(N^2*N^(3/2:ℝ)*P⁻¹+N^2) ≤ 4*(M*N)^2*P
  have part (x : ℝ) (hx : 0 ≤ x) (hxp : x ≤ p^(2/3:ℝ)) : x^(3/2:ℝ)*P⁻¹ ≤ P := by
    rw [← div_eq_mul_inv,div_le_iff₀ hP0]
    simpa only [← pow_two,hP2] using hthree x hx hxp
  have both : M^(3/2:ℝ)*N^(3/2:ℝ)*(P^2)⁻¹ ≤ P := by
    rw [← div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos hP0),hP2,mul_comm P p]
    exact hmn
  have hsum : (M^(3/2:ℝ)*P⁻¹+1)*(N^(3/2:ℝ)*P⁻¹+1) ≤ 4*P := by
    rw [← inv_pow] at both
    nlinarith only [part M hm hM,part N hn hN,hP,both]
  calc _ = (M*N)^2*((M^(3/2:ℝ)*P⁻¹+1)*(N^(3/2:ℝ)*P⁻¹+1)) := by ring
       _ ≤ (M*N)^2*(4*P) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
       _ = _ := by ring
end FMPrime

namespace FMPrime
open Finset
variable {p : ℕ} [NeZero p]

lemma mass_nonneg (s : Finset ℕ) (u : ℕ → ZMod p) (d : ZMod p) : 0 ≤ mass s u d := by
  unfold mass
  positivity

lemma mass_sum (s : Finset ℕ) (u : ℕ → ZMod p) : ∑ d : ZMod p, mass s u d = (s.card:ℝ)^2 := by
  have hh := collect s u (fun _ => (1:ℝ))
  simpa [mass,pow_two] using hh.symm

lemma bilinear_eighth (s t : Finset ℕ) (u v : ℕ → ZMod p) (α β : ℕ → ℂ)
    (ha : ∀ m, ‖α m‖ ≤ 1) (hb : ∀ n, ‖β n‖ ≤ 1) :
    ‖∑ i ∈ s, ∑ j ∈ t, α i*β j*ZMod.stdAddChar (u i*v j)‖^8 ≤
      ((s.card:ℝ)*t.card)^4 * p * (∑ d : ZMod p, mass s u d ^2)*(∑ d : ZMod p, mass t v d ^2) := by
  let F := fun i j => ZMod.stdAddChar (u i*v j)
  have corr i j : (∑ m ∈ s, F m i * (starRingEnd ℂ) (F m j)) = raw s u (v i-v j) := by
    unfold raw
    apply sum_congr rfl
    intro m _
    dsimp [F]
    rw [conj_char,← AddChar.map_add_eq_mul,mul_sub,sub_eq_add_neg]
  have h1 := FouvryMichelTypeII.bounded_gram s t α β F ha hb
  simp_rw [corr] at h1
  rw [collect t v (fun d => ‖raw s u d‖)] at h1
  change _ ≤ _*(∑ d : ZMod p, mass t v d * ‖raw s u d‖) at h1
  have h2 := fourth_weighted univ (mass t v) (fun d => ‖raw s u d‖) (fun i _ => mass_nonneg t v i)
  rw [mass_sum, fourth_raw] at h2
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 4
  rw [mul_pow] at h3
  let Z := ‖∑ i ∈ s, ∑ j ∈ t, α i*β j*F i j‖
  change Z^8 ≤ _
  calc Z^8 = (Z^2)^4 := by ring
       _ ≤ _ := h3
       _ ≤ _ := (mul_le_mul_of_nonneg_left h2 (show 0 ≤ (s.card:ℝ)^4 by positivity)).trans_eq (by ring)

end FMPrime

namespace FMPrime
open Finset Real

lemma take_eighth {S D p X ε : ℝ} (hs : 0 ≤ S) (hd : 1 ≤ D) (hp : 1 ≤ p)
    (hx : 0 ≤ X) (he : 0 ≤ ε)
    (h : S^8 ≤ 4*(D*p^ε)^2*X^6*p^(3/2:ℝ)) :
    S ≤ 4*D*p^ε*(X^(3/4:ℝ)*p^(3/16:ℝ)) := by
  let W := D*p^ε
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hd (Real.one_le_rpow hp he)
  have hW2 : 4*W^2 ≤ (4*W)^8 := by
    have ht : 1 ≤ 4*W := by linarith
    have h2 := pow_le_pow_right₀ ht (by decide : 2 ≤ 8)
    nlinarith only [h2,sq_nonneg W]
  have hX : (X^(3/4:ℝ))^8=X^6 := by
    rw [←Real.rpow_mul_natCast hx]; norm_num
  have hP : (p^(3/16:ℝ))^8=p^(3/2:ℝ) := by
    rw [←Real.rpow_mul_natCast (show 0 ≤ p by linarith)]; norm_num
  have ht : S^8 ≤ (4*W*(X^(3/4:ℝ)*p^(3/16:ℝ)))^8 := by
    rw [mul_pow, mul_pow (X^(3/4:ℝ)), hX, hP]
    exact h.trans (by
      calc 4*W^2*X^6*p^(3/2:ℝ) = (4*W^2)*(X^6*p^(3/2:ℝ)) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hW2 (by positivity))
  rw [mul_assoc 4 D]
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity) ht

lemma middle_blocks (ε : ℝ) (hε : 0 < ε) : ∃ D : ℝ, 1 ≤ D ∧
    ∀ (p M N K L : ℕ) [Fact p.Prime], 3 ≤ p → 0 < K → 0 < L →
    M+K ≤ p-1 → N+L ≤ p-1 → (K:ℝ) ≤ (p:ℝ)^(2/3:ℝ) →
    (L:ℝ) ≤ (p:ℝ)^(2/3:ℝ) → K*L ≤ p →
    ∀ s ⊆ Ioc M (M+K), ∀ t ⊆ Ioc N (N+L), ∀ (c : ZMod p), IsUnit c →
    ∀ (α β : ℕ → ℂ), (∀ m, ‖α m‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) →
    ‖∑ i ∈ s, ∑ j ∈ t, α i*β j*ZMod.stdAddChar ((c*(i:ZMod p)⁻¹)*(j:ZMod p)⁻¹)‖ ≤
      4*D*(p:ℝ)^ε * ((((K*L:ℕ):ℝ)^(3/4:ℝ))*(p:ℝ)^(3/16:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := energy_bound ε hε
  let D := max 1 C
  refine ⟨D,le_max_left ..,?_⟩
  intro p M N K L hp h3 hK hL hM hN hk hl hkl s hs t ht c hc α β ha hβ
  let u := fun m : ℕ => c*(m:ZMod p)⁻¹
  let v := fun n : ℕ => (n:ZMod p)⁻¹
  let E := fun x : ℕ => (x:ℝ)^(7/2:ℝ)*(p:ℝ)^(-(1/2:ℝ))+(x:ℝ)^2
  have Bs := hb p M K h3 hK hM s hs c hc
  have Bt := hb p N L h3 hL hN t ht 1 isUnit_one
  simp only [one_mul] at Bt
  have h8 := bilinear_eighth s t u v α β ha hβ
  have ecs : (s.card:ℝ) ≤ K := by
    exact_mod_cast (card_le_card hs).trans_eq (by rw [Nat.card_Ioc]; omega)
  have ect : (t.card:ℝ) ≤ L := by
    exact_mod_cast (card_le_card ht).trans_eq (by rw [Nat.card_Ioc]; omega)
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have he := two_energy hp1 (Nat.cast_nonneg K) (Nat.cast_nonneg L) hk hl (by exact_mod_cast hkl)
  change E K*E L ≤ _ at he
  have eK : 0 ≤ E K := by dsimp [E]; positivity
  have eL : 0 ≤ E L := by dsimp [E]; positivity
  have hD : C ≤ D := le_max_right .. 
  apply take_eighth (norm_nonneg _) (le_max_left ..) hp1 (by positivity) hε.le
  push_cast
  calc _ ≤ _ := h8
       _ ≤ ((K:ℝ)*L)^4*p * ((D*(p:ℝ)^ε)*E K) * ((D*(p:ℝ)^ε)*E L) := by
         gcongr
         · exact Bs.trans (by dsimp [E]; gcongr)
         · exact Bt.trans (by dsimp [E]; gcongr)
       _ = ((K:ℝ)*L)^4*p*(D*(p:ℝ)^ε)^2*(E K*E L) := by ring
       _ ≤ ((K:ℝ)*L)^4*p*(D*(p:ℝ)^ε)^2*(4*((K:ℝ)*L)^2*(p:ℝ)^(1/2:ℝ)) := by gcongr
       _ = _ := by
         have p3 : (p:ℝ)^(3/2:ℝ) = p*(p:ℝ)^(1/2:ℝ) := by
           conv_rhs => lhs; rw [← Real.rpow_one (p:ℝ)]
           rw [← Real.rpow_add (by positivity)]; norm_num
         rw [p3]; ring
end FMPrime

namespace FMPrime
open FouvryMichelTypeII Finset

lemma long_rect (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (p M N A B : ℕ) [Fact p.Prime], 3 ≤ p → A+M < p → B+N < p →
    ∀ (a : ℤ), a.natAbs.Coprime p → ∀ (α β : ℕ → ℂ),
    (∀ m, ‖α m‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) →
    ‖∑ i ∈ Ioc A (A+M), ∑ j ∈ Ioc B (B+N), α i*β j*kernel p a i j‖ ^ 2 ≤
      (M:ℝ)*((N:ℝ)*M + (N:ℝ)^2*(C*(p:ℝ)^(1/2+ε))) := by
  obtain ⟨c,hc,hcomp⟩ := Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion ε hε
  refine ⟨2*c,by positivity,?_⟩
  intro p M N A B hp hp3 hM hN a ha α β hα hβ
  let S := Ioc A (A+M)
  let T := Ioc B (B+N)
  have hS : S.card=M := by simp [S,Nat.card_Ioc]
  have hT : T.card=N := by simp [T,Nat.card_Ioc]
  let C := 2*c*(p:ℝ)^(1/2+ε)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  by_cases hM0 : M=0
  · simp [hM0]
  have hg := bounded_gram S T α β (kernel p a) hα hβ
  let H i j := ‖∑ m ∈ S, kernel p a m i*(starRingEnd ℂ) (kernel p a m j)‖
  have triv i j : H i j ≤ M := by
    apply (norm_sum_le _ _).trans
    simp [norm_mul,Complex.norm_conj,norm_kernel,hS]
  have off i (hi : i ∈ T) j (hj : j ∈ T) (hne : i ≠ j) : H i j ≤ C := by
    have hi' := (mem_Ioc.mp hi).2.trans_lt hN
    have hj' := (mem_Ioc.mp hj).2.trans_lt hN
    have hn : (i:ZMod p) ≠ (j:ZMod p) := by
      intro h; apply hne
      simpa only [ZMod.val_natCast_of_lt hi',ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val h
    have hb := hcomp p A M (freq p a i j) hp.out.two_le (Nat.one_le_iff_ne_zero.mpr hM0) (freq_coprime p a ha i j hn)
    have eqS : ∀ [DecidablePred (fun n : ℕ => n.Coprime p)], (Ioc A (A+M)).filter (fun n => n.Coprime p) = S := by
      intro _
      apply filter_true_of_mem
      intro m hm
      have ⟨h₁,h₂⟩ := mem_Ioc.mp hm
      exact ((hp.out.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_of_lt h₁) (h₂.trans_lt hM))).symm
    rw [@eqS (fun n => Classical.propDecidable _)] at hb
    dsimp only [H]
    simp_rw [kernel_corr]
    refine hb.trans ?_
    have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
    have hd : (M:ℝ)/p ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast (show M ≤ p by omega))
    have ht : 1 ≤ (p:ℝ)^(1/2+ε) := Real.one_le_rpow hp1 (by linarith)
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left (hd.trans ht) hc.le]
  have each (i) (hi : i ∈ T) : ∑ j ∈ T,H i j ≤ M+N*C := by
    calc _ ≤ ∑ j ∈ T, ((if i=j then (M:ℝ) else 0)+C) := by
           apply sum_le_sum; intro j hj
           by_cases hij : i=j
           · simp [hij]; linarith [triv j j]
           · simpa [hij] using off i hi j hj hij
         _ = _ := by simp [sum_add_distrib, hi, hT]
  change _ ≤ (S.card:ℝ)*∑ i ∈ T,∑ j ∈ T,H i j at hg
  rw [hS] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M))
  calc _ ≤ ∑ _i ∈ T, ((M:ℝ)+N*C) := sum_le_sum each
       _ = _ := by rw [sum_const,hT,nsmul_eq_mul]; dsimp [C]; ring
end FMPrime

namespace FMPrime
lemma long_scalar (M N X p C ε S : ℝ) (hm : 0 < M) (hn : 0 < N) (hx : 0 < X)
    (hp : 1 ≤ p) (hxp : X ≤ p) (hprod : M*N ≤ X) (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hsml : p^(1/8:ℝ) ≤ 4*N) (hbig : p^(5/8:ℝ) ≤ M)
    (hs : S^2 ≤ M*(N*M+N^2*(C*p^(1/2+ε)))) :
    S ≤ (4+C)*p^ε*(X^(3/4:ℝ)*p^(3/16:ℝ)) := by
  have hp0 : 0 < p := by linarith
  let T := X^(3/4:ℝ)*p^(3/16:ℝ)
  have ht : 0 ≤ T := by dsimp [T]; positivity
  have hT : T^2 = X^(3/2:ℝ)*p^(3/8:ℝ) := by
    dsimp [T]; rw [mul_pow,←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hp0.le]; norm_num
  have hpow : X^2 = X^(3/2:ℝ)*X^(1/2:ℝ) := by
    rw [← Real.rpow_add hx]; norm_num
  have hxhalf : X^(1/2:ℝ) ≤ p^(1/2:ℝ) := Real.rpow_le_rpow hx.le hxp (by norm_num)
  have hsmall : X^(1/2:ℝ) ≤ 4*N*p^(3/8:ℝ) := by
    apply hxhalf.trans
    calc _ = p^(1/8:ℝ)*p^(3/8:ℝ) := by rw [← Real.rpow_add hp0]; norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_right hsml (by positivity)
  have hlarge : X^(1/2:ℝ)*p^(1/2:ℝ) ≤ M*p^(3/8:ℝ) := by
    calc _ ≤ p^(1/2:ℝ)*p^(1/2:ℝ) := mul_le_mul_of_nonneg_right hxhalf (by positivity)
         _ = p^(5/8:ℝ)*p^(3/8:ℝ) := by rw [←Real.rpow_add hp0,←Real.rpow_add hp0]; norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_right hbig (by positivity)
  have hMN := pow_le_pow_left₀ (mul_nonneg hm.le hn.le) hprod 2
  have h1 : M^2*N ≤ 4*T^2 := by
    apply le_of_mul_le_mul_right (a := N) _ hn
    calc M^2*N*N = (M*N)^2 := by ring
         _ ≤ X^2 := hMN
         _ ≤ _ := by rw [hpow,hT]; nlinarith only [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ X^(3/2:ℝ) by positivity)]
  have h2 : M*N^2*p^(1/2:ℝ) ≤ T^2 := by
    apply le_of_mul_le_mul_right (a := M) _ hm
    calc M*N^2*p^(1/2:ℝ)*M = (M*N)^2*p^(1/2:ℝ) := by ring
         _ ≤ X^2*p^(1/2:ℝ) := mul_le_mul_of_nonneg_right hMN (by positivity)
         _ ≤ _ := by rw [hpow,hT]; nlinarith only [mul_le_mul_of_nonneg_left hlarge (show 0 ≤ X^(3/2:ℝ) by positivity)]
  have hw := Real.one_le_rpow hp he
  let D := (4+C)*p^ε
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) hw
  have hcoef : 4+C*p^ε ≤ D^2 := by
    have hlin : 4+C*p^ε ≤ D := by dsimp [D]; linarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ D) (sub_nonneg.mpr hD)]
  rw [Real.rpow_add hp0] at hs
  have hh : S^2 ≤ (D*T)^2 := by
    have hh2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hc (Real.rpow_nonneg hp0.le ε))
    have hh3 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg T)
    nlinarith only [hs,h1,hh2,hh3]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (by linarith) ht) hh
end FMPrime

namespace FMPrime
open Finset FouvryMichelTypeII

lemma rectangles (ε : ℝ) (hε : 0 < ε) : ∃ D : ℝ, 0 < D ∧
    ∀ (p X K L A B : ℕ) [Fact p.Prime], 3 ≤ p → 0 < X → X ≤ p →
    0 < K → 0 < L → A+K < p → B+L < p → K*L ≤ X →
    (p:ℝ)^(1/8:ℝ) ≤ 4*K → (p:ℝ)^(1/8:ℝ) ≤ 4*L →
    ∀ a : ℤ, a.natAbs.Coprime p → ∀ α β : ℕ → ℂ,
    (∀ m, ‖α m‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) →
    ‖∑ i ∈ Ioc A (A+K), ∑ j ∈ Ioc B (B+L), α i*β j*kernel p a i j‖ ≤
      D*(p:ℝ)^ε*((X:ℝ)^(3/4:ℝ)*(p:ℝ)^(3/16:ℝ)) := by
  obtain ⟨D,hD,hm⟩ := middle_blocks ε hε
  obtain ⟨C,hC,hl⟩ := long_rect ε hε
  let W := max (4*D) (4+C)
  refine ⟨W,lt_of_lt_of_le (by linarith : 0 < 4*D) (le_max_left ..),?_⟩
  intro p X K L A B hp hp3 hx hxp hk0 hl0 hak hbl hkl hk hl' a ha α β hα hβ
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hKL : (K:ℝ)*L ≤ X := by exact_mod_cast hkl
  have cap : (p:ℝ)^(5/8:ℝ) ≤ (p:ℝ)^(2/3:ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have hc : IsUnit (a:ZMod p) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact hp.out.coprime_iff_not_dvd.mp ha.symm (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h))
  have H (z Z : ℝ) (hz : Z ≤ z*(p:ℝ)^ε*((X:ℝ)^(3/4:ℝ)*(p:ℝ)^(3/16:ℝ))) (hw : z ≤ W) :
      Z ≤ W*(p:ℝ)^ε*((X:ℝ)^(3/4:ℝ)*(p:ℝ)^(3/16:ℝ)) := hz.trans (by gcongr)
  by_cases hkbig : (p:ℝ)^(2/3:ℝ) ≤ K
  · apply H (4+C) _ _ (le_max_right ..)
    exact long_scalar _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) hp1
      (by exact_mod_cast hxp) hKL hε.le hC.le hl' (cap.trans hkbig) (hl p K L A B hp3 hak hbl a ha α β hα hβ)
  by_cases hlbig : (p:ℝ)^(2/3:ℝ) ≤ L
  · apply H (4+C) _ _ (le_max_right ..)
    rw [sum_comm]
    have he (i j) : α i*β j*kernel p a i j = β j*α i*kernel p a j i := by
      unfold kernel; rw [mul_comm (α i)]; congr 2; ring
    simp_rw [he]
    exact long_scalar _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) hp1
      (by exact_mod_cast hxp) (mul_comm (L:ℝ) K ▸ hKL) hε.le hC.le hk (cap.trans hlbig)
      (hl p L K B A hp3 hbl hak a ha β α hβ hα)
  apply H (4*D) _ _ (le_max_left ..)
  have hh := hm p A B K L hp3 hk0 hl0 (by omega) (by omega) (le_of_not_ge hkbig)
    (le_of_not_ge hlbig) (hkl.trans hxp) _ (Finset.Subset.refl _) _ (Finset.Subset.refl _) a hc α β hα hβ
  apply hh.trans
  gcongr
end FMPrime

namespace FMPrime

lemma small_range (p X : ℕ) (a : ℤ) (hX : 1 ≤ X) (hp : 1 ≤ p)
    (h : (X:ℝ) ≤ (p:ℝ)^(3/4:ℝ)) :
    ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n.Coprime p),
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          Complex.exp (2*(Real.pi:ℂ)*Complex.I*((a*((n:ZMod p)⁻¹.val:ℤ)):ℂ)/(p:ℂ))‖ ≤
      (Real.log 4+4)*((X:ℝ)^(3/4:ℝ)*(p:ℝ)^(3/16:ℝ)) := by
  have hn (n : ℕ) : ‖Complex.exp (2*(Real.pi:ℂ)*Complex.I*((a*((n:ZMod p)⁻¹.val:ℤ)):ℂ)/(p:ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.div_re,Complex.mul_re,Complex.mul_im]
  have hh (n : ℕ) : ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ = ArithmeticFunction.vonMangoldt n := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hψ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at hψ
  have hl : (X:ℝ)^(1/4:ℝ) ≤ (p:ℝ)^(3/16:ℝ) := by
    calc _ ≤ ((p:ℝ)^(3/4:ℝ))^(1/4:ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
         _ = _ := by rw [← Real.rpow_mul (Nat.cast_nonneg p)]; norm_num
  have hXpos : 0 < (X:ℝ) := by exact_mod_cast hX
  have bound : (X:ℝ) ≤ (X:ℝ)^(3/4:ℝ)*(p:ℝ)^(3/16:ℝ) := by
    calc _ = (X:ℝ)^(3/4:ℝ)*(X:ℝ)^(1/4:ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul,hn,hh,mul_one]
  have hsub : ((Finset.Icc 1 X).filter (fun n : ℕ => n.Coprime p)) ⊆ Finset.Icc 0 X := by
    intro n hn'
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_Icc.mp (Finset.mem_filter.mp hn').1).2⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
    (hψ.trans (mul_le_mul_of_nonneg_left bound (by positivity)))
end FMPrime

namespace FMPrime
open FouvryMichelTypeII Finset

noncomputable def inverseWeight (p : ℕ) [Fact p.Prime] (a : ℤ) (n : ℕ) : ℂ :=
  if n.Coprime p then ZMod.stdAddChar ((a:ZMod p)*(n:ZMod p)⁻¹) else 0

lemma weight_norm (p : ℕ) [Fact p.Prime] (a : ℤ) (n : ℕ) : ‖inverseWeight p a n‖ ≤ 1 := by
  unfold inverseWeight
  split
  · exact (Circle.norm_coe _).le
  · simp

lemma weight_mul (p : ℕ) [Fact p.Prime] (a : ℤ) (m n : ℕ) :
    inverseWeight p a (m*n) = if m.Coprime p ∧ n.Coprime p then kernel p a m n else 0 := by
  unfold inverseWeight kernel
  simp only [Nat.coprime_mul_iff_left]
  split
  · push_cast; rw [mul_inv_rev]; ring_nf
  · rfl

lemma prefix_bound (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, ∀ [Fact p.Prime],
    3 ≤ p → ∀ a : ℤ, a.natAbs.Coprime p → ∀ m T : ℕ, T ≤ p →
    ‖∑ n ∈ Ioc 0 T, inverseWeight p a (m*n)‖ ≤ C*(p:ℝ)^(1/2+ε) := by
  obtain ⟨C,hC,hh⟩ := Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion ε hε
  refine ⟨2*C,by positivity,?_⟩
  intro p hp hp3 a ha m T hT
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hpow : 1 ≤ (p:ℝ)^(1/2+ε) := Real.one_le_rpow hp1 (by linarith)
  by_cases h0 : T = 0
  · subst T; simp; positivity
  by_cases hm : m.Coprime p
  · have hmn : (m:ZMod p) ≠ 0 := (ZMod.isUnit_iff_coprime m p).mpr hm |>.ne_zero
    let b := freq p a m 0
    have hb : b.natAbs.Coprime p := freq_coprime p a ha m 0 (by simpa using hmn)
    have hc := hh p 0 T b (by omega) (by omega) hb
    simp only [zero_add] at hc
    have eqn (n : ℕ) : kernel p a m n = Complex.exp (2*(Real.pi:ℂ)*Complex.I*((b*((n:ZMod p)⁻¹.val:ℤ)):ℂ)/(p:ℂ)) := by
      rw [← Int.cast_mul,← ZMod.stdAddChar_coe]
      unfold kernel
      congr 1
      push_cast
      simp [b, freq_cast]
    letI : DecidablePred (fun n : ℕ => n.Coprime p) := fun _ => Classical.propDecidable _
    have he : (∑ n ∈ Ioc 0 T, inverseWeight p a (m*n)) =
        ∑ n ∈ (Ioc 0 T).filter (fun n => n.Coprime p), Complex.exp (2*(Real.pi:ℂ)*Complex.I*((b*((n:ZMod p)⁻¹.val:ℤ)):ℂ)/(p:ℂ)) := by
      rw [sum_filter]
      apply sum_congr rfl; intro n _
      rw [weight_mul]
      by_cases hn : n.Coprime p
      · rw [if_pos ⟨hm,hn⟩,if_pos hn,eqn]
      · rw [if_neg (fun h => hn h.2),if_neg hn]
    rw [he]
    apply hc.trans
    have hdiv : (T:ℝ)/p ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hT)
    nlinarith [mul_le_mul_of_nonneg_left (hdiv.trans hpow) hC.le]
  · simp [weight_mul,hm]; positivity
end FMPrime

namespace FMPrime
open Finset
lemma restricted_bound (S T I J : Finset ℕ) (hI : I ⊆ S) (hJ : J ⊆ T)
    (k : ℕ → ℕ → ℂ) (F G : ℕ → ℂ) (A B W : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hf : ∀ i ∈ I, ‖F i‖ ≤ A) (hg : ∀ j ∈ J, ‖G j‖ ≤ B)
    (h : ∀ α β : ℕ → ℂ, (∀ i, ‖α i‖ ≤ 1) → (∀ j, ‖β j‖ ≤ 1) →
      ‖∑ i ∈ S, ∑ j ∈ T, α i*β j*k i j‖ ≤ W) :
    ‖∑ i ∈ I, ∑ j ∈ J, F i*G j*k i j‖ ≤ A*B*W := by
  classical
  let f i := if i ∈ I then F i/(A:ℂ) else 0
  let g j := if j ∈ J then G j/(B:ℂ) else 0
  have weight (H : Finset ℕ) (w : ℕ → ℂ) (C : ℝ) (hc : 0<C) (hh : ∀ i ∈ H, ‖w i‖ ≤ C) (i) :
      ‖(if i ∈ H then w i/(C:ℂ) else 0)‖ ≤ 1 := by
    by_cases hi : i ∈ H
    · rw [if_pos hi,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
      exact (div_le_one hc).2 (hh i hi)
    · simp [hi]
  have hh := h f g (weight I F A hA hf) (weight J G B hB hg)
  have H :
      (∑ i ∈ I, ∑ j ∈ J, F i*G j*k i j) =
      (A:ℂ)*(B:ℂ)*(∑ i ∈ S, ∑ j ∈ T, f i*g j*k i j) := by
    rw [← sum_subset hI (f := fun i => ∑ j ∈ T, f i*g j*k i j) (by
      intro i hi hn; simp [f,hn]), mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← sum_subset hJ (f := fun j => f i*g j*k i j) (by intro j hj hn; simp [g,hn]),mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [f,g,if_pos hi,if_pos hj]
    field_simp [Complex.ofReal_ne_zero.mpr hA.ne',Complex.ofReal_ne_zero.mpr hB.ne']
    <;> ring
  rw [H,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hA,abs_of_pos hB]
  exact mul_le_mul_of_nonneg_left hh (by positivity)
end FMPrime

namespace FMPrime
open Finset OAI.Problem337 FouvryMichelTypeII

lemma block_budget (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ (p X U : ℕ) [Fact p.Prime], 3 ≤ p → 1 < X → X ≤ p → 2 ≤ U →
    (p:ℝ)^(1/8:ℝ) ≤ 2*U →
    ∀ (a : ℤ), a.natAbs.Coprime p → ∀ j : ℕ,
    ‖Vaughan.typeIIBlock X U U j (inverseWeight p a)‖ ≤
      (3+2*Real.log (X+1:ℕ))*(C*(p:ℝ)^δ*(Real.log X))*((p:ℝ)^δ*((X:ℝ)^(3/4:ℝ)*(p:ℝ)^(3/16:ℝ))) := by
  classical
  obtain ⟨D,hD,hr⟩ := rectangles δ hδ
  obtain ⟨A,hA,hd⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow hδ
  refine ⟨A*D,by positivity,?_⟩
  intro p X U hp hp3 hx hxp hU hroot a ha j
  let K := 2^j
  let L := X/K
  let I := VaughanDyadic.shell U X j
  let J := Ioc U L
  let k := kernel p a
  let f := fun i => (Vaughan.typeIICoefficient U i : ℂ)
  let g := fun j => (ArithmeticFunction.vonMangoldt j : ℂ)
  let Z := fun i n => f i*g n*inverseWeight p a (i*n)
  change ‖∑ i ∈ I, ∑ n ∈ J, if i*n ≤ X then Z i n else 0‖ ≤ _
  have logpos : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hx)
  have lognon : 0 ≤ Real.log (X+1:ℕ) := Real.log_natCast_nonneg _
  by_cases hI : I.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hI]; simp only [sum_empty,sum_const_zero,norm_zero]; positivity
  by_cases hJ : J.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hJ]; simp only [sum_empty,sum_const_zero,norm_zero]; positivity
  obtain ⟨m,hm⟩ := hI
  have hmem := VaughanDyadic.mem_shell.mp hm
  obtain ⟨n,hn⟩ := hJ
  have hJL := mem_Ioc.mp hn
  have hK : 0 < K := by dsimp [K]; positivity
  have hKL : K*L ≤ X := Nat.mul_div_le X K
  have hm2 : m < 2*K := by simpa only [K,pow_succ,mul_comm] using hmem.2.2.2
  have hK2 : 2 ≤ K := by omega
  have hL2 : 2 < L := by omega
  have hak : K-1+K < p := by
    have hh : K*2 ≤ K*L := Nat.mul_le_mul_left K (by omega)
    omega
  have hbl : 0+L < p := by
    have hh : 2*L ≤ K*L := Nat.mul_le_mul_right L hK2
    omega
  have hIs : I ⊆ Ioc (K-1) (K-1+K) := by
    intro i hi
    have hm' := VaughanDyadic.mem_shell.mp hi
    have hlt : i < 2*K := by simpa only [K,pow_succ,mul_comm] using hm'.2.2.2
    have hle : K ≤ i := hm'.2.2.1
    exact mem_Ioc.mpr (by omega)
  have hJs : J ⊆ Ioc 0 (0+L) := by intro i hi; have := mem_Ioc.mp hi; exact mem_Ioc.mpr (by omega)
  have hKr : (p:ℝ)^(1/8:ℝ) ≤ 4*K := hroot.trans (by exact_mod_cast (show 2*U ≤ 4*K by omega))
  have hLr : (p:ℝ)^(1/8:ℝ) ≤ 4*L := hroot.trans (by exact_mod_cast (show 2*U ≤ 4*L by omega))
  let W := D*(p:ℝ)^δ*((X:ℝ)^(3/4:ℝ)*(p:ℝ)^(3/16:ℝ))
  have rect := hr p X K L (K-1) 0 hp3 (by omega) hxp hK (by omega) hak hbl hKL hKr hLr a ha
  let A' := A*(p:ℝ)^δ
  have hA' : 0 < A' := by dsimp [A']; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have fi (i) (hi : i ∈ I) : ‖f i‖ ≤ A' := by
    have h := VaughanDyadic.mem_shell.mp hi
    rw [show ‖f i‖ = |Vaughan.typeIICoefficient U i| from Complex.norm_real _]
    refine (Vaughan.abs_typeIICoefficient_le_divisors_card U i).trans ((hd i (by omega)).trans ?_)
    dsimp [A']; gcongr; exact_mod_cast (h.2.1.trans hxp)
  have gj (j) (hj : j ∈ J) : ‖g j‖ ≤ Real.log X := by
    have hj' := mem_Ioc.mp hj
    have hj0 : 0 < j := by omega
    have hjX : j ≤ X := hj'.2.trans (Nat.div_le_self ..)
    rw [show ‖g j‖ = |ArithmeticFunction.vonMangoldt j| from Complex.norm_real _, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hjX))
  have hZ (i) (hi : i ∈ I) (n) (hn : n ∈ J) : inverseWeight p a (i*n) = k i n := by
    have h := mem_Ioc.mp (hIs hi)
    have h' := mem_Ioc.mp (hJs hn)
    have cop (t : ℕ) (h1 : 0 < t) (h2 : t < p) : t.Coprime p :=
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h1 h2)).symm
    exact (weight_mul ..).trans (if_pos ⟨cop i (by omega) (by omega),cop n (by omega) (by omega)⟩)
  have cut := KcSqrtLogCutoff.cutoff_le_rectangles I J (q := X+1)
    (fun n hn => Nat.lt_succ_of_le ((mem_Ioc.mp hn).2.trans (Nat.div_le_self ..)))
    (fun i => X/i+1) (fun i _ => Nat.succ_le_succ (Nat.div_le_self ..)) Z
    (A'*Real.log X*W) (by positivity) (by
      intro u v hu hv
      have hh := restricted_bound _ _ I J hIs hJs k (fun i => u i*f i) (fun n => v n*g n)
        A' (Real.log X) W hA' logpos
        (fun i hi => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hu i hi) |>.trans (fi i hi))
        (fun n hn => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hv n hn) |>.trans (gj n hn))
        rect
      refine le_trans (le_of_eq (congrArg norm ?_)) hh
      simp only [mul_sum]
      apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro n hn
      dsimp only [Z]
      rw [hZ i hi n hn]; ring)
  refine le_trans (le_of_eq (congrArg norm ?_)) (cut.trans_eq (by dsimp [A',W]; ring))
  apply sum_congr rfl; intro i hi
  apply sum_congr rfl; intro n _
  have hi0 : 0 < i := lt_of_le_of_lt (Nat.zero_le _) (VaughanDyadic.mem_shell.mp hi).1
  have eqp : i*n ≤ X ↔ n < X/i+1 := by rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hi0, mul_comm]
  simp only [eqp]
end FMPrime

namespace FMPrime
open Real
lemma log_budget {δ : ℝ} (hd : 0<δ) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ p X : ℕ, 1 ≤ X → X ≤ p →
     Real.log X ≤ K*(p:ℝ)^δ ∧
     1+Real.log X / Real.log 2 ≤ K*(p:ℝ)^δ ∧
     3+2*Real.log ((X+1:ℕ):ℝ) ≤ K*(p:ℝ)^δ := by
  let k := 1/δ
  let b := 1+k/Real.log 2
  let c := 3+2*(Real.log 2+k)
  let K := max 1 (max k (max b c))
  refine ⟨K,le_max_left ..,?_⟩
  intro p X hX hXp
  let Y := (p:ℝ)^δ
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast hX.trans hXp
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY : 1 ≤ Y := Real.one_le_rpow hp hd.le
  have hl : Real.log X ≤ k*Y := by
    refine (Real.log_le_log hx (by exact_mod_cast hXp)).trans ((Real.log_le_rpow_div (Nat.cast_nonneg p) hd).trans_eq ?_)
    dsimp [k,Y]; ring
  have hj : Real.log ((X+1:ℕ):ℝ) ≤ Real.log 2 + Real.log X := by
    rw [← Real.log_mul (by norm_num) hx.ne']
    apply Real.log_le_log (by positivity)
    push_cast
    linarith [show (1:ℝ) ≤ X by exact_mod_cast hX]
  have compare {z : ℝ} (hz : z ≤ K) : z*Y ≤ K*Y := mul_le_mul_of_nonneg_right hz (by linarith)
  refine ⟨hl.trans (compare ((le_max_left ..).trans (le_max_right ..))),?_,?_⟩
  · apply le_trans _ (compare (((le_max_left b c).trans (le_max_right ..)).trans (le_max_right ..)))
    have ht := div_le_div_of_nonneg_right hl h2.le
    change 1+Real.log X/Real.log 2 ≤ (1+k/Real.log 2)*Y
    calc _ ≤ Y+(k*Y)/Real.log 2 := add_le_add hY ht
         _ = _ := by ring
  · apply le_trans _ (compare (((le_max_right b c).trans (le_max_right ..)).trans (le_max_right ..)))
    dsimp [c]
    nlinarith only [hj,hl,hY,mul_nonneg h2.le (sub_nonneg.mpr hY)]

noncomputable def level (p : ℕ) := max 2 ⌊(p:ℝ)^(1/8:ℝ)⌋₊

lemma level_bounds {p : ℕ} (hp : 3 ≤ p) :
    2 ≤ level p ∧ level p ≤ p ∧ (level p : ℝ) ≤ 2*(p:ℝ)^(1/8:ℝ) ∧ (p:ℝ)^(1/8:ℝ) ≤ 2*level p := by
  let Z := (p:ℝ)^(1/8:ℝ)
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hz : 1 ≤ Z := Real.one_le_rpow h1 (by norm_num)
  have hzp : Z ≤ (p:ℝ) := by dsimp [Z]; exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hf : (⌊Z⌋₊:ℝ) ≤ Z := Nat.floor_le (by linarith)
  have hf2 : Z < (⌊Z⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have hU : 2 ≤ level p := le_max_left ..
  have hUf : ⌊Z⌋₊ ≤ level p := le_max_right ..
  refine ⟨hU,max_le (by omega) (by exact_mod_cast hf.trans hzp),?_,?_⟩
  · change ((max 2 ⌊Z⌋₊ : ℕ):ℝ) ≤ 2*Z
    rw [Nat.cast_max]
    exact max_le (by norm_num; linarith) (by linarith)
  · change Z ≤ 2*(level p:ℝ)
    have hh : (⌊Z⌋₊:ℝ) ≤ level p := by exact_mod_cast hUf
    have hh' : (2:ℝ) ≤ level p := by exact_mod_cast hU
    linarith
lemma target_scale {p X : ℝ} (hp : 0 < p) (hx : 0 ≤ X) (hh : p^(3/4:ℝ) ≤ X) :
    (p^(1/8:ℝ))^2 * p^(1/2:ℝ) ≤ X^(3/4:ℝ)*p^(3/16:ℝ) := by
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) hh (by norm_num : (0:ℝ) ≤ 3/4)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le (3/16:ℝ)))
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
  norm_num
end FMPrime

namespace FMPrime

lemma total_budget (u z v y t K C D : ℝ) (hu : 0 ≤ u) (hz : 1 ≤ z) (hv : 1 ≤ v)
    (hy : 1 ≤ y) (huk : u ≤ 2*z) (hscale : z^2*v ≤ t) (hK : 0<K) (hC : 0<C) (hD : 0<D) :
    u*(K*y)+2*(K*y)*(u*(C*(v*y)))+(K*y)*(u^2*(C*(v*y)))+
      (K*y)*((K*y)*(D*y*(K*y))*(y*t)) ≤
      (2*K+8*K*C+K^3*D)*y^5*t := by
  have hz0 : 0 ≤ z := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hzv : z*v ≤ t := by
    apply le_trans _ hscale
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz)]) hv0
  have hzt : z ≤ t := (le_mul_of_one_le_right hz0 hv).trans hzv
  have ht : 0 ≤ t := hz0.trans hzt
  have h1 : u ≤ 2*t := by linarith
  have h2 : u*v ≤ 2*t := by nlinarith only [mul_le_mul_of_nonneg_right huk hv0,hzv]
  have h3 : u^2*v ≤ 4*t := by
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu huk 2) hv0
    nlinarith only [hh,hscale]
  have yy : y ≤ y^5 := by simpa using (pow_le_pow_right₀ hy (by decide : 1 ≤ 5))
  have yy2 : y^2 ≤ y^5 := pow_le_pow_right₀ hy (by decide : 2 ≤ 5)
  have hshort : u*(K*y) ≤ 2*K*y^5*t := by
    calc _ = K*y*u := by ring
         _ ≤ K*y^5*(2*t) := by gcongr
         _ = _ := by ring
  have hi : 2*(K*y)*(u*(C*(v*y))) ≤ 4*K*C*y^5*t := by
    calc _ = 2*K*C*y^2*(u*v) := by ring
         _ ≤ 2*K*C*y^5*(2*t) := by gcongr
         _ = _ := by ring
  have hii : (K*y)*(u^2*(C*(v*y))) ≤ 4*K*C*y^5*t := by
    calc _ = K*C*y^2*(u^2*v) := by ring
         _ ≤ K*C*y^5*(4*t) := by gcongr
         _ = _ := by ring
  nlinarith only [hshort,hi,hii]
end FMPrime

namespace FMPrime
open Finset OAI.Problem337 FouvryMichelTypeII

lemma weight_eq (p X : ℕ) [Fact p.Prime] (a : ℤ) [DecidablePred (fun n : ℕ => n.Coprime p)] :
    (∑ n ∈ (Icc 1 X).filter (fun n => n.Coprime p), (ArithmeticFunction.vonMangoldt n:ℂ) *
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*((a*((n:ZMod p)⁻¹.val:ℤ)):ℂ)/(p:ℂ))) =
      Vaughan.weightedSum (Ioc 0 X) (inverseWeight p a) ArithmeticFunction.vonMangoldt := by
  rw [sum_filter, Vaughan.positive_interval]
  unfold Vaughan.weightedSum
  apply sum_congr rfl
  intro n _
  by_cases hn : n.Coprime p
  · rw [if_pos hn]
    simp only [inverseWeight, if_pos hn]
    congr 1
    have h := kernel_exp p a 1 n
    simpa only [one_mul,kernel,Nat.cast_one,inv_one,mul_one] using h
  · rw [if_neg hn]; simp [inverseWeight,hn]

lemma large (δ : ℝ) (hδ : 0 < δ) : ∃ D : ℝ, 0 < D ∧ ∀ p X : ℕ, ∀ [Fact p.Prime],
    3 ≤ p → 1 < X → X ≤ p → (p:ℝ)^(3/4:ℝ) ≤ X →
    ∀ a : ℤ, a.natAbs.Coprime p →
    ‖Vaughan.weightedSum (Ioc 0 X) (inverseWeight p a) ArithmeticFunction.vonMangoldt‖ ≤
      D*((p:ℝ)^δ)^5*((X:ℝ)^(3/4:ℝ)*(p:ℝ)^(3/16:ℝ)) := by
  obtain ⟨K,hK1,hlog⟩ := log_budget hδ
  obtain ⟨C,hC,hpre⟩ := prefix_bound δ hδ
  obtain ⟨D,hD,hblock⟩ := block_budget δ hδ
  have hK : 0 < K := by linarith
  refine ⟨2*K+8*K*C+K^3*D,by positivity,?_⟩
  intro p X hp hp3 hx hxp hbig a ha
  let u := level p
  let z := (p:ℝ)^(1/8:ℝ)
  let y := (p:ℝ)^δ
  let v := (p:ℝ)^(1/2:ℝ)
  let t := (X:ℝ)^(3/4:ℝ)*(p:ℝ)^(3/16:ℝ)
  let w := inverseWeight p a
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hy : 1 ≤ y := Real.one_le_rpow hp1 hδ.le
  have hz : 1 ≤ z := Real.one_le_rpow hp1 (by norm_num)
  have hv : 1 ≤ v := Real.one_le_rpow hp1 (by norm_num)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hscale : z^2*v ≤ t := target_scale (by positivity) (Nat.cast_nonneg X) hbig
  obtain ⟨hu2,hup,hu,hul⟩ := level_bounds hp3
  have hxlog := hlog p X (by omega) hxp
  have hulog := (hlog p u (by omega) hup).1
  have hpwr : (p:ℝ)^(1/2+δ) = v*y := Real.rpow_add (by positivity) _ _
  have B0 : 0 ≤ C*(v*y) := by positivity
  have inner (i k : ℕ) (hk : k ≤ X/i) : ‖∑ n ∈ Ioc 0 k, w (i*n)‖ ≤ C*(v*y) := by
    rw [← hpwr]
    exact hpre p hp3 a ha i k ((hk.trans (Nat.div_le_self ..)).trans hxp)
  have hmass (n : ℕ) : (∑ _i ∈ Ioc 0 (min n X), C*(v*y)) ≤ (n:ℝ)*(C*(v*y)) := by
    simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left n X) B0
  have s₀ := Vaughan.norm_short_vonMangoldt_sum_le X u w (fun n _ => weight_norm p a n)
  have s₁ := Vaughan.first_typeI_bound w X u (fun _ => C*(v*y)) (fun i _ k hk => inner i k hk)
  have s₂ := Vaughan.second_typeI_bound w X u u (fun _ => C*(v*y)) (fun i _ => inner i _ le_rfl)
  let B := (3+2*Real.log (X+1:ℕ))*(D*y*Real.log X)*(y*t)
  have hb : 0 ≤ B := by
    have hh := Real.log_natCast_nonneg (X+1)
    dsimp [B]; positivity
  have s₃ := Vaughan.norm_typeII_le_dyadic_log_budget X u u w B hb (fun j _ => hblock p X u hp3 hx hxp hu2 hul a ha j)
  have sumBound (x₀ x₁ x₂ x₃ : ℂ) : ‖x₀+x₁-x₂+x₃‖ ≤ ‖x₀‖+‖x₁‖+‖x₂‖+‖x₃‖ :=
    by linarith only [norm_add_le (x₀+x₁-x₂) x₃,norm_sub_le (x₀+x₁) x₂,norm_add_le x₀ x₁]
  rw [Vaughan.weighted_identity _ _ u u]
  refine (sumBound ..).trans ?_
  apply le_trans _ (total_budget (u:ℝ) z v y t K C D (Nat.cast_nonneg _) hz hv hy hu hscale hK hC hD)
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · exact s₀.trans (mul_le_mul_of_nonneg_left hulog (Nat.cast_nonneg _))
      · apply s₁.trans
        gcongr
        · exact hxlog.1
        · exact hmass u
    · apply s₂.trans
      have hh := hmass (u*u)
      push_cast at hh
      rw [pow_two]
      exact mul_le_mul hxlog.1 hh (sum_nonneg (fun _ _ => B0)) (by positivity)
  · apply s₃.trans
    dsimp only [B]
    gcongr
    · exact hxlog.2.1
    · exact hxlog.2.2
    · exact hxlog.1
end FMPrime

open FMPrime

theorem Conjectures.Goldbach.FouvryMichel1998PrimesModularInverseThreeQuarters : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (p X : ℕ) (a : ℤ),
      Nat.Prime p → 3 ≤ p → Nat.Coprime a.natAbs p →
      1 ≤ X → X ≤ p →
      ‖∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n p),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((a * ((n : ZMod p)⁻¹.val : ℤ)) : ℂ) / (p : ℂ))‖ ≤
        C * ((p : ℝ) ^ ε) *
          (((X : ℝ) ^ ((3 : ℝ) / 4)) * ((p : ℝ) ^ ((3 : ℝ) / 16)) +
           ((X : ℝ) ^ ((1 : ℝ) / 2)) * ((p : ℝ) ^ ((3 : ℝ) / 8)))) := by
  classical
  intro ε hε
  obtain ⟨D,hD,h⟩ := large (ε/5) (by positivity)
  let C := max D (Real.log 4+4)
  have hDC : D ≤ C := le_max_left ..
  have hCnon : 0 ≤ C := hD.le.trans hDC
  refine ⟨C,hD.trans_le (le_max_left ..),?_⟩
  intro p X a hp hp3 ha hx hxp
  letI : Fact p.Prime := ⟨hp⟩
  let T := (X:ℝ)^(3/4:ℝ)*(p:ℝ)^(3/16:ℝ)
  let R := (X:ℝ)^(1/2:ℝ)*(p:ℝ)^(3/8:ℝ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpow : 1 ≤ (p:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hp.one_le) hε.le
  rw [weight_eq]
  change _ ≤ C*(p:ℝ)^ε*(T+R)
  by_cases hs : (X:ℝ) ≤ (p:ℝ)^(3/4:ℝ)
  · have hh := small_range p X a hx hp.one_le hs
    rw [weight_eq] at hh
    apply hh.trans
    change (Real.log 4+4)*T ≤ _
    apply mul_le_mul _ (by linarith) hT (by dsimp [C]; positivity)
    exact (le_max_right ..).trans (le_mul_of_one_le_right hCnon hpow)
  · have h1 : 1 ≤ (p:ℝ)^(3/4:ℝ) := Real.one_le_rpow (by exact_mod_cast hp.one_le) (by norm_num)
    have hx' : 1 < X := by exact_mod_cast (h1.trans_lt (lt_of_not_ge hs))
    have hh := h p X hp3 hx' hxp (le_of_not_ge hs) a ha
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)] at hh
    rw [show ε/5*((5:ℕ):ℝ)=ε by push_cast; ring] at hh
    apply hh.trans
    change D*(p:ℝ)^ε*T ≤ _
    exact mul_le_mul (mul_le_mul_of_nonneg_right hDC (by positivity)) (by linarith) hT (mul_nonneg hCnon (by positivity))
