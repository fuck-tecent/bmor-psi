import Mathlib

section

/- SPDX-License-Identifier: Apache-2.0
   Contributor: kronos-00.
   Adapted from PrimeProduct.lean and DivisorBound.lean in
   Conjectures.Goldbach.GouRatiosPointwiseContinuation, goldbach-proofs,
   commit a606aaa77dd21fde2bbf4f7ae080ff6d33659ee3.
   The two source modules are joined into one file.
-/

open scoped Topology
open Set Filter
namespace GouPrimeProduct
noncomputable section

theorem bound {A ε:ℝ} (hA:1 ≤ A) (hε:0<ε) : ∃ C:ℝ,0<C ∧ ∀ n:ℕ,0<n → ∀ f:ℕ→ℝ,
    (∀p∈n.primeFactors,0 ≤ f p ∧ f p ≤ A) → ∏p∈n.primeFactors,f p ≤ C*(n:ℝ)^ε := by
  have ht:=tendsto_rpow_atTop hε
  obtain ⟨B,hB⟩:=eventually_atTop.mp (ht.eventually (eventually_ge_atTop A))
  obtain ⟨K,hK⟩:=exists_nat_gt B
  refine ⟨A^K,by positivity,?_⟩
  intro n hn f hf
  let S:=n.primeFactors.filter (fun p=>p<K)
  have hScard:S.card ≤ K:=by
    apply (Finset.card_le_card (show S⊆Finset.range K from ?_)).trans_eq (Finset.card_range K)
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hp1 (p:ℕ) (hp:p∈n.primeFactors) : 1 ≤ (p:ℝ):=by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  have hpoint (p:ℕ) (hp:p∈n.primeFactors) : f p ≤ (if p<K then A else 1)*(p:ℝ)^ε:=by
    split_ifs with hk
    · exact (hf p hp).2.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow (hp1 p hp) hε.le))
    · rw [one_mul]
      exact (hf p hp).2.trans (hB p (hK.le.trans (by exact_mod_cast (Nat.le_of_not_gt hk))))
  have hprod:(∏p∈n.primeFactors,(if p<K then A else 1))=A^S.card:=by
    rw [← Finset.prod_filter]
    exact Finset.prod_const _
  have hrad:(∏p∈n.primeFactors,(p:ℝ)) ≤ (n:ℝ):=by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  calc
    _ ≤ ∏p∈n.primeFactors,(if p<K then A else 1)*(p:ℝ)^ε :=
      Finset.prod_le_prod₀ (fun p hp=>(hf p hp).1) hpoint
    _ = A^S.card*(∏p∈n.primeFactors,(p:ℝ))^ε := by
      have he (T:Finset ℕ) : (∏p∈T,(p:ℝ)^ε)=(∏p∈T,(p:ℝ))^ε := by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert p T hp ih =>
          rw [Finset.prod_insert hp,Finset.prod_insert hp,ih,Real.mul_rpow (Nat.cast_nonneg p) (Finset.prod_nonneg fun _ _=>by positivity)]
      rw [Finset.prod_mul_distrib,hprod,he]
    _ ≤ A^K*(n:ℝ)^ε := by
      apply mul_le_mul (pow_le_pow_right₀ hA hScard) (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _=>by positivity) hrad hε.le) (by positivity) (by positivity)

end
end GouPrimeProduct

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

end

section

namespace AquilaRow

theorem gcd_weight_on_class {x T e v : ℕ} (hv : v ∣ T) :
    (x * e).gcd v = (x.gcd T * e).gcd v := by
  have hve : v ∣ T * e := dvd_mul_of_dvd_left hv e
  rw [← Nat.gcd_mul_right, Nat.gcd_assoc, Nat.gcd_eq_right hve]

theorem divisor_on_class {x T e v : ℕ} (hv : v ∣ T) :
    v ∣ x * e ↔ v ∣ x.gcd T * e := by
  rw [← Nat.gcd_eq_right_iff_dvd, ← Nat.gcd_eq_right_iff_dvd,
    gcd_weight_on_class hv]

theorem row_lcm_divisor_on_class {x e l m : ℕ} (hl : 0 < l) :
    m ∣ (x*e).lcm l ↔ m ∣ (x.gcd (l*m)*e).lcm l := by
  let T := l*m
  let g := (x*e).gcd l
  have hclass : g = (x.gcd T*e).gcd l := gcd_weight_on_class (dvd_mul_right l m)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hl
  have hmg : m*g ∣ T := by
    dsimp [T]
    rw [Nat.mul_comm l]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  calc
    m ∣ (x*e).lcm l ↔ m*g ∣ ((x*e).lcm l)*g := (mul_dvd_mul_iff_right hg.ne').symm
    _ ↔ m*g ∣ x*(e*l) := by rw [show (x*e).lcm l*g = x*e*l by
                                  simp [g, Nat.mul_comm],
                                Nat.mul_assoc]
    _ ↔ m*g ∣ x.gcd T*(e*l) := divisor_on_class hmg
    _ ↔ m*g ∣ ((x.gcd T*e).lcm l)*g := by
      rw [hclass, Nat.mul_comm ((x.gcd T*e).lcm l), Nat.gcd_mul_lcm, Nat.mul_assoc]
    _ ↔ m ∣ (x.gcd T*e).lcm l := mul_dvd_mul_iff_right hg.ne'

theorem gcd_fiber_weight {T u n H : ℕ} (hu : 0 < u) (huT : u ∣ T)
    (huH : u.Coprime H) :
    (if (u*n).gcd T = u ∧ (u*n).Coprime H
      then (ArithmeticFunction.moebius (u*n) : ℝ) / (u*n : ℕ) else 0) =
    (ArithmeticFunction.moebius u : ℝ) / u *
      (if n.Coprime (T*H) then (ArithmeticFunction.moebius n : ℝ) / n else 0) := by
  obtain ⟨t,rfl⟩ := huT
  have hc : (u*n).gcd (u*t) = u ↔ n.Coprime t := by
    rw [Nat.gcd_mul_left]
    simp [Nat.Coprime, hu.ne']
  by_cases hnu : n.Coprime u
  · simp only [hc, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hnu.symm,
      Int.cast_mul, Nat.cast_mul]
    split_ifs <;> first | (exfalso; tauto) | ring
  · have hs : ¬Squarefree (u*n) := fun h => hnu (Nat.coprime_of_squarefree_mul h).symm
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, Nat.coprime_mul_iff_right,
      hnu]

theorem gcd_fiber_sum {a b T u H : ℕ} (hu : 0 < u) (huT : u ∣ T)
    (huH : u.Coprime H) :
    (∑ n ∈ (Finset.Ioc a b).filter (fun n => n.gcd T = u ∧ n.Coprime H),
      (ArithmeticFunction.moebius n : ℝ) / n) =
    (ArithmeticFunction.moebius u : ℝ) / u *
      ∑ n ∈ (Finset.Ioc (a/u) (b/u)).filter (fun n => n.Coprime (T*H)),
        (ArithmeticFunction.moebius n : ℝ) / n := by
  classical
  let f := fun (n : ℕ) => if n.gcd T = u ∧ n.Coprime H
    then (ArithmeticFunction.moebius n : ℝ) / n else 0
  let U := Finset.Ioc (a/u) (b/u)
  have hmem (n : ℕ) : u*n ∈ Finset.Ioc a b ↔ n ∈ U := by
    simp only [U, Finset.mem_Ioc, Nat.div_lt_iff_lt_mul hu, Nat.le_div_iff_mul_le hu,
      Nat.mul_comm u n]
  have him : (Finset.Ioc a b).filter (fun n => u ∣ n) = U.image (u * ·) := by
    ext n
    constructor
    · intro h
      obtain ⟨hn, j, rfl⟩ := Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨j, (hmem j).1 hn, rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(hmem j).2 hj, dvd_mul_right _ _⟩
  rw [Finset.sum_filter]
  change ∑ n ∈ Finset.Ioc a b, f n = _
  calc
    _ = ∑ n ∈ (Finset.Ioc a b).filter (fun n => u ∣ n), f n := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro n hn hnot
      have hnd : ¬u ∣ n := fun hd => hnot (Finset.mem_filter.mpr ⟨hn,hd⟩)
      have hne : n.gcd T ≠ u := fun h => hnd (h ▸ Nat.gcd_dvd_left n T)
      simp [f, hne]
    _ = ∑ n ∈ U, f (u*n) := by
      rw [him, Finset.sum_image]
      exact fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hu h
    _ = _ := by
      rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n _ => gcd_fiber_weight hu huT huH)

end AquilaRow

end

section

namespace AquilaRowCRT

theorem residue_unique {N a q t k l b c : ℕ}
    (hk : k.Coprime (a*q)) (hl : l.Coprime (a*t))
    (hb : b < k.lcm l) (hc : c < k.lcm l)
    (bk : (a*q*b) % k = N % k) (bl : (a*t*b) % l = N % l)
    (ck : (a*q*c) % k = N % k) (cl : (a*t*c) % l = N % l) : b = c := by
  have ek : a*q*b ≡ a*q*c [MOD k] := bk.trans ck.symm
  have el : a*t*b ≡ a*t*c [MOD l] := bl.trans cl.symm
  exact (Nat.mod_lcm (Nat.ModEq.cancel_left_of_coprime hk ek)
    (Nat.ModEq.cancel_left_of_coprime hl el)).eq_of_lt_of_lt hb hc

theorem residue_card_le_one {N a q t k l : ℕ}
    (hk : k.Coprime (a*q)) (hl : l.Coprime (a*t)) :
    ((Finset.range (k.lcm l)).filter (fun b =>
      (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro b hb c hc
  obtain ⟨hb₁, bk, bl⟩ := Finset.mem_filter.mp hb
  obtain ⟨hc₁, ck, cl⟩ := Finset.mem_filter.mp hc
  exact residue_unique hk hl (Finset.mem_range.mp hb₁) (Finset.mem_range.mp hc₁)
    bk bl ck cl

theorem gcd_lcm_split {d k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0) (hd : d ∣ k.lcm l) :
    (d.gcd k).lcm (d.gcd l) = d := by
  have hs := Nat.lcm_ne_zero hk hl
  have hd₀ := ne_zero_of_dvd_ne_zero hs hd
  have hgk := (Nat.gcd_pos_of_pos_left k (Nat.pos_of_ne_zero hd₀)).ne'
  have hgl := (Nat.gcd_pos_of_pos_left l (Nat.pos_of_ne_zero hd₀)).ne'
  apply Nat.eq_of_factorization_eq (Nat.lcm_ne_zero hgk hgl) hd₀
  intro p
  have hh := (Nat.factorization_le_iff_dvd hd₀ hs).mpr hd p
  rw [Nat.factorization_lcm hk hl] at hh
  rw [Nat.factorization_lcm hgk hgl, Nat.factorization_gcd hd₀ hk, Nat.factorization_gcd hd₀ hl]
  change d.factorization p ≤ max (k.factorization p) (l.factorization p) at hh
  change max (min (d.factorization p) (k.factorization p))
      (min (d.factorization p) (l.factorization p)) = d.factorization p
  omega

theorem residue_mod_iff {N a q t k l b r d : ℕ}
    (hk₀ : k ≠ 0) (hl₀ : l ≠ 0) (hk : k.Coprime (a*q)) (hl : l.Coprime (a*t))
    (hd : d ∣ k.lcm l) (bk : (a*q*b) % k = N % k) (bl : (a*t*b) % l = N % l)
    (hrk : a*q*r ≤ N) (hrl : a*t*r ≤ N) :
    r % d = b % d ↔ (d.gcd k) ∣ (N - a*q*r) ∧ (d.gcd l) ∣ (N - a*t*r) := by
  have bk' : a*q*b ≡ N [MOD d.gcd k] :=
    Nat.ModEq.of_dvd (Nat.gcd_dvd_right d k) bk
  have bl' : a*t*b ≡ N [MOD d.gcd l] :=
    Nat.ModEq.of_dvd (Nat.gcd_dvd_right d l) bl
  constructor
  · intro hr
    have h : r ≡ b [MOD d] := hr
    exact ⟨(((h.of_dvd (Nat.gcd_dvd_left d k)).mul_left (a*q)).trans bk').dvd',
      (((h.of_dvd (Nat.gcd_dvd_left d l)).mul_left (a*t)).trans bl').dvd'⟩
  · rintro ⟨erk, erl⟩
    have ek := ((Nat.modEq_iff_dvd' hrk).mpr erk).trans bk'.symm
    have el := ((Nat.modEq_iff_dvd' hrl).mpr erl).trans bl'.symm
    have hk' := hk.coprime_dvd_left (Nat.gcd_dvd_right d k)
    have hl' := hl.coprime_dvd_left (Nat.gcd_dvd_right d l)
    have h := Nat.mod_lcm (Nat.ModEq.cancel_left_of_coprime hk' ek)
      (Nat.ModEq.cancel_left_of_coprime hl' el)
    rwa [gcd_lcm_split hk₀ hl₀ hd] at h

theorem modulus_dvd_product {N a q t k l b r d : ℕ}
    (hk₀ : k ≠ 0) (hl₀ : l ≠ 0) (hd : d ∣ k.lcm l)
    (bk : (a*q*b) % k = N % k) (bl : (a*t*b) % l = N % l)
    (hr : r % d = b % d) : d ∣ (N - a*q*r) * (N - a*t*r) := by
  have h : r ≡ b [MOD d] := hr
  have ak : a*q*b ≡ N [MOD d.gcd k] := Nat.ModEq.of_dvd (Nat.gcd_dvd_right d k) bk
  have al : a*t*b ≡ N [MOD d.gcd l] := Nat.ModEq.of_dvd (Nat.gcd_dvd_right d l) bl
  have erk := (((h.of_dvd (Nat.gcd_dvd_left d k)).mul_left (a*q)).trans ak).dvd'
  have erl := (((h.of_dvd (Nat.gcd_dvd_left d l)).mul_left (a*t)).trans al).dvd'
  calc
    d = (d.gcd k).lcm (d.gcd l) := (gcd_lcm_split hk₀ hl₀ hd).symm
    _ ∣ (d.gcd k) * (d.gcd l) :=
      Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    _ ∣ _ := Nat.mul_dvd_mul erk erl

theorem solve_unit_mod {n c : ℕ} (hn : n ≠ 0) (hc : n.Coprime c) (N : ℕ) :
    ∃ b : ℕ, c*b ≡ N [MOD n] := by
  have hn' := Nat.pos_of_ne_zero hn
  let f : Fin n → Fin n := fun x => ⟨c*x.val % n, Nat.mod_lt _ hn'⟩
  have hi : Function.Injective f := by
    intro x y h
    have e : c*x.val ≡ c*y.val [MOD n] := congrArg Fin.val h
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc e).eq_of_lt_of_lt x.isLt y.isLt)
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hi (⟨N % n, Nat.mod_lt _ hn'⟩ : Fin n)
  exact ⟨x.val, congrArg Fin.val hx⟩

theorem residue_exists_unique {N a q t k l : ℕ}
    (hk₀ : k ≠ 0) (hl₀ : l ≠ 0)
    (hk : k.Coprime (a*q)) (hl : l.Coprime (a*t))
    (hg : k.gcd l ∣ max q t - min q t) :
    ∃! b : ℕ, b < k.lcm l ∧ (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l := by
  obtain ⟨x, hx⟩ := solve_unit_mod hk₀ hk N
  obtain ⟨y, hy⟩ := solve_unit_mod hl₀ hl N
  have compat : q ≡ t [MOD k.gcd l] := by
    rcases le_total q t with h | h
    · exact (Nat.modEq_iff_dvd' h).mpr (by simpa [min_eq_left h, max_eq_right h] using hg)
    · exact ((Nat.modEq_iff_dvd' h).mpr (by simpa [min_eq_right h, max_eq_left h] using hg)).symm
  have hxy : x ≡ y [MOD k.gcd l] := by
    have e : a*q*x ≡ a*t*y [MOD k.gcd l] :=
      (hx.of_dvd (Nat.gcd_dvd_left _ _)).trans (hy.of_dvd (Nat.gcd_dvd_right _ _)).symm
    exact Nat.ModEq.cancel_left_of_coprime (hk.coprime_dvd_left (Nat.gcd_dvd_left _ _))
      (e.trans ((compat.mul_left a).mul_right y).symm)
  let z := Nat.chineseRemainder' hxy
  have hz := Nat.chineseRemainder'_lt_lcm hxy hk₀ hl₀
  have zk : a*q*z.val ≡ N [MOD k] := (z.property.1.mul_left (a*q)).trans hx
  have zl : a*t*z.val ≡ N [MOD l] := (z.property.2.mul_left (a*t)).trans hy
  exact ⟨z.val, ⟨hz, zk, zl⟩, fun c hc => residue_unique hk hl hc.1 hz hc.2.1 hc.2.2 zk zl⟩

end AquilaRowCRT

end

section

private theorem aquila_center_zero (m : ℕ) (hm : 1 < m) (D : ℕ) (I : Finset ℕ) :
    (∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
      (((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))) = 0 := by
  have hz : (∑ d ∈ m.divisors, ArithmeticFunction.moebius (m/d)) = (0 : ℤ) := by
    rw [Nat.sum_div_divisors, ← ArithmeticFunction.coe_zeta_mul_apply,
      ArithmeticFunction.coe_zeta_mul_moebius, ArithmeticFunction.one_apply_ne (by omega)]
  have hzr : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m/d) : ℝ)) = 0 := by
    exact_mod_cast hz
  calc
    _ = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m/d) : ℝ) *
        (((I.card : ℝ) * (D.totient : ℝ)) / (D : ℝ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdn : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hdn
      rw [div_mul_eq_div_div]
      field_simp
    _ = 0 := by rw [← Finset.sum_mul, hzr, zero_mul]

theorem aquila_row_divisors_le (T : Finset ℕ) (B P : ℕ) (hP : P ≠ 0)
    (hT : T ⊆ Finset.Icc 1 B) :
    (∑ m ∈ T, ∑ d ∈ m.divisors.filter (fun d => d ∣ P), d) ≤
      B * P.divisors.card := by
  classical
  have hfilter (m : ℕ) (hm : m ∈ T) :
      m.divisors.filter (fun d => d ∣ P) = P.divisors.filter (fun d => d ∣ m) := by
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp (hT hm)).1; omega
    ext d
    simp [Nat.mem_divisors, hm0, hP, and_comm]
  have hrest (d : ℕ) : (T.filter (fun m => d ∣ m)).card * d ≤ B := by
    have hsub : T.filter (fun m => d ∣ m) ⊆ (Finset.Ioc 0 B).filter (fun m => d ∣ m) := by
      intro m hm
      obtain ⟨hM, hd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hT hM)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hhi⟩, hd⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
    exact (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self B d)
  calc
    _ = ∑ m ∈ T, ∑ d ∈ P.divisors, if d ∣ m then d else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hfilter m hm, Finset.sum_filter]
    _ = ∑ d ∈ P.divisors, (T.filter (fun m => d ∣ m)).card * d := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      simp [← Finset.sum_filter]
    _ ≤ ∑ _d ∈ P.divisors, B := Finset.sum_le_sum (fun d _ => hrest d)
    _ = B * P.divisors.card := by simp [Nat.mul_comm]

end

section

namespace AquilaRow

open scoped Classical

def rowAllowed (N H _J K R G diff m d A C e l n : ℕ) : Prop :=
  n*e ≤ N ∧ K < n*e ∧ (n*e).Coprime H ∧
  R ≤ G*(n*e).lcm l ∧ (n*e).gcd l ≤ G ∧ (n*e).gcd l ∣ diff ∧
  m ∣ (n*e).lcm l ∧ (n*e).gcd d ∣ A ∧ l.gcd d ∣ C

def classAllowed (H G diff m d A C e l u : ℕ) : Prop :=
  e.Coprime H ∧ (u*e).gcd l ≤ G ∧ (u*e).gcd l ∣ diff ∧
  m ∣ (u*e).lcm l ∧ (u*e).gcd d ∣ A ∧ l.gcd d ∣ C

def rowLower (J K R G e l u : ℕ) : ℕ :=
  max J (max (K/e) ((R*(u*e).gcd l - 1)/(G*e*l)))

theorem rowAllowed_on_class {N H J K R G diff m d A C e l n u : ℕ}
    (he : 0 < e) (hl : 0 < l) (hG : 0 < G) (hR : 0 < R) (hd : d ∣ m)
    (hu : n.gcd (l*m) = u) :
    (n ∈ Finset.Ioc J N ∧ rowAllowed N H J K R G diff m d A C e l n) ↔
    (classAllowed H G diff m d A C e l u ∧
     n ∈ Finset.Ioc (rowLower J K R G e l u) (N/e) ∧ n.Coprime H) := by
  have hgl : (n*e).gcd l = (u*e).gcd l := by
    rw [← hu]; exact gcd_weight_on_class (dvd_mul_right l m)
  have hgd : (n*e).gcd d = (u*e).gcd d := by
    rw [← hu]; exact gcd_weight_on_class (dvd_trans hd (dvd_mul_left m l))
  have hml : m ∣ (n*e).lcm l ↔ m ∣ (u*e).lcm l := by
    rw [← hu]; exact row_lcm_divisor_on_class hl
  let g := (u*e).gcd l
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hl
  have hp : (n*e).lcm l*g = n*e*l := by
    change (n*e).lcm l*((u*e).gcd l) = _
    rw [← hgl, Nat.mul_comm, Nat.gcd_mul_lcm]
  have hcut : R ≤ G*(n*e).lcm l ↔ (R*g-1)/(G*e*l) < n := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.mul_pos hG he) hl)]
    have hpos := Nat.mul_pos hR hg
    have heq : G*(n*e).lcm l*g = n*(G*e*l) := by
      calc
        _ = G*((n*e).lcm l*g) := Nat.mul_assoc _ _ _
        _ = _ := by rw [hp]; ac_rfl
    rw [← heq]
    have hiff : R*g ≤ (G*(n*e).lcm l)*g ↔ R ≤ G*(n*e).lcm l :=
      Nat.mul_le_mul_right_iff hg
    omega
  have hupper : n*e ≤ N ↔ n ≤ N/e := (Nat.le_div_iff_mul_le he).symm
  have hlower : K < n*e ↔ K/e < n := (Nat.div_lt_iff_lt_mul he).symm
  have hre : n ≤ N/e → n ≤ N := fun h => h.trans (Nat.div_le_self N e)
  simp only [rowAllowed, classAllowed, Finset.mem_Ioc, rowLower, max_lt_iff,
    hcut, hupper, hlower, hgl, hgd, hml, Nat.coprime_mul_iff_left]
  tauto

theorem partition_bound {N H J K R G diff m d A C e l : ℕ} {E : ℝ}
    (hm : 0 < m) (he : 0 < e) (hl : 0 < l) (hG : 0 < G) (hR : 0 < R)
    (hd : d ∣ m) (hE : 0 ≤ E)
    (htail : ∀ u ∈ (l*m).divisors, ∀ a b : ℕ, J ≤ a → b ≤ N →
      |∑ n ∈ (Finset.Ioc a b).filter (fun n => n.gcd (l*m) = u ∧ n.Coprime H),
        (ArithmeticFunction.moebius n : ℝ) / n| ≤ E) :
    |∑ n ∈ (Finset.Ioc J N).filter (fun n => rowAllowed N H J K R G diff m d A C e l n),
      ((ArithmeticFunction.moebius n : ℝ) / n) * ((n*e).gcd l : ℝ)| ≤
    ((l*m).divisors.card : ℝ) * ((G : ℝ)*E) := by
  classical
  let S := (Finset.Ioc J N).filter (fun n => rowAllowed N H J K R G diff m d A C e l n)
  let W := fun n : ℕ => ((ArithmeticFunction.moebius n : ℝ) / n) * ((n*e).gcd l : ℝ)
  have hmap : ∀ n ∈ S, n.gcd (l*m) ∈ (l*m).divisors := fun n _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (Nat.mul_pos hl hm).ne'⟩
  change |∑ n ∈ S, W n| ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ u ∈ (l*m).divisors, |∑ n ∈ S.filter (fun n => n.gcd (l*m) = u), W n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ (l*m).divisors, (G:ℝ)*E := by
      apply Finset.sum_le_sum
      intro u hu
      let L := rowLower J K R G e l u
      let U := N/e
      let T := (Finset.Ioc L U).filter (fun n => n.gcd (l*m) = u ∧ n.Coprime H)
      have heq (n : ℕ) : n ∈ S.filter (fun n => n.gcd (l*m) = u) ↔
          n ∈ T ∧ classAllowed H G diff m d A C e l u := by
        simp only [S, T, Finset.mem_filter]
        by_cases h : n.gcd (l*m) = u
        · rw [rowAllowed_on_class he hl hG hR hd h]
          tauto
        · tauto
      by_cases hok : classAllowed H G diff m d A C e l u
      · have hset : S.filter (fun n => n.gcd (l*m) = u) = T := by
          ext n
          simp [heq n, hok]
        rw [hset]
        have hn (n : ℕ) (h : n ∈ T) : (n*e).gcd l = (u*e).gcd l := by
          rw [← (Finset.mem_filter.mp h).2.1]
          exact gcd_weight_on_class (dvd_mul_right l m)
        have hw : (∑ n ∈ T, W n) = (∑ n ∈ T, (ArithmeticFunction.moebius n : ℝ)/n) *
            ((u*e).gcd l : ℝ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun n h => by simp [W, hn n h])
        have habs : |(((u*e).gcd l : ℕ) : ℝ)| = (((u*e).gcd l : ℕ) : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        rw [hw, abs_mul, habs, mul_comm (G:ℝ)]
        exact mul_le_mul (htail u hu L U (le_max_left _ _) (Nat.div_le_self _ _))
          (by exact_mod_cast hok.2.1) (Nat.cast_nonneg _) hE
      · have hempty : S.filter (fun n => n.gcd (l*m) = u) = ∅ := by
          ext n
          simp [heq n, hok]
        rw [hempty, Finset.sum_empty, abs_zero]
        positivity
    _ = _ := by simp

end AquilaRow

end

section

namespace AquilaRowCRT

private theorem aquila_center_zero (m : ℕ) (hm : 1 < m) (D : ℕ) (I : Finset ℕ) :
    (∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
      (((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))) = 0 := by
  have hz : (∑ d ∈ m.divisors, ArithmeticFunction.moebius (m/d)) = (0 : ℤ) := by
    rw [Nat.sum_div_divisors, ← ArithmeticFunction.coe_zeta_mul_apply,
      ArithmeticFunction.coe_zeta_mul_moebius, ArithmeticFunction.one_apply_ne (by omega)]
  have hzr : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m/d) : ℝ)) = 0 := by
    exact_mod_cast hz
  calc
    _ = ∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m/d) : ℝ) *
        (((I.card : ℝ) * (D.totient : ℝ)) / (D : ℝ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdn : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hdn
      rw [div_mul_eq_div_div]
      field_simp
    _ = 0 := by rw [← Finset.sum_mul, hzr, zero_mul]

noncomputable def frozenKernel (N a q t D k l B₀ B : ℕ) (I : Finset ℕ) : ℝ :=
  let s := k.lcm l
  (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
      (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
    ∑ m ∈ s.divisors.filter (fun m => B₀ < m ∧ m ≤ B),
      ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
        (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
          ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))) / (s : ℝ)

theorem kernel_rewrite {N a q t D k l B₀ B : ℕ} {I : Finset ℕ}
    (hk₀ : k ≠ 0) (hl₀ : l ≠ 0) (hk : k.Coprime (a*q)) (hl : l.Coprime (a*t))
    (hg : k.gcd l ∣ max q t - min q t) (hB : 1 ≤ B₀)
    (hrI : ∀ r ∈ I, a*q*r ≤ N ∧ a*t*r ≤ N) :
    frozenKernel N a q t D k l B₀ B I =
      ∑ r ∈ I.filter (fun r => r.Coprime D),
        ∑ m ∈ (Finset.Ioc B₀ B).filter (fun m => m ∣ k.lcm l),
          ∑ d ∈ m.divisors.filter (fun d =>
            d.gcd k ∣ N-a*q*r ∧ d.gcd l ∣ N-a*t*r),
            (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) / (k.lcm l : ℝ) := by
  classical
  obtain ⟨b, ⟨hb, bk, bl⟩, hu⟩ := residue_exists_unique hk₀ hl₀ hk hl hg (N := N)
  have hfiber : (Finset.range (k.lcm l)).filter (fun w : ℕ =>
      (a*q*w) % k = N % k ∧ (a*t*w) % l = N % l) = {b} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨hu w, fun hw => hw ▸ ⟨hb, bk, bl⟩⟩
  let T := (Finset.Ioc B₀ B).filter (fun m => m ∣ k.lcm l)
  let J := I.filter (fun r => r.Coprime D)
  let P := fun r d : ℕ => d.gcd k ∣ N-a*q*r ∧ d.gcd l ∣ N-a*t*r
  let weight := fun m d : ℕ => (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ)
  have hs := Nat.lcm_ne_zero hk₀ hl₀
  have hT : (k.lcm l).divisors.filter (fun m => B₀ < m ∧ m ≤ B) = T := by
    ext m
    simp [T, Nat.mem_divisors, hs, and_comm]
  have hm' (m : ℕ) (hm : m ∈ T) :
      (∑ d ∈ m.divisors, weight m d *
        (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
          ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))) =
      ∑ r ∈ J, ∑ d ∈ m.divisors.filter (P r), weight m d := by
    obtain ⟨hmI, hmd⟩ := Finset.mem_filter.mp hm
    have hmlt := (Finset.mem_Ioc.mp hmI).1
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    have hz := aquila_center_zero m (by omega) D I
    change (∑ d ∈ m.divisors, weight m d * _) = 0 at hz
    rw [hz, sub_zero]
    calc
      _ = ∑ d ∈ m.divisors, ∑ r ∈ J, if P r d then weight m d else 0 := by
        apply Finset.sum_congr rfl
        intro d hd
        have hds := dvd_trans (Nat.dvd_of_mem_divisors hd) hmd
        have hfilters : I.filter (fun r => r.Coprime D ∧ r % d = b % d) =
            J.filter (fun r => P r d) := by
          ext r
          simp only [J, Finset.mem_filter]
          constructor
          · rintro ⟨hr, hcop, heq⟩
            exact ⟨⟨hr, hcop⟩, (residue_mod_iff hk₀ hl₀ hk hl hds bk bl
              (hrI r hr).1 (hrI r hr).2).mp heq⟩
          · rintro ⟨⟨hr, hcop⟩, heq⟩
            exact ⟨hr, hcop, (residue_mod_iff hk₀ hl₀ hk hl hds bk bl
              (hrI r hr).1 (hrI r hr).2).mpr heq⟩
        rw [hfilters, ← Finset.sum_filter]
        simp [mul_comm]
      _ = ∑ r ∈ J, ∑ d ∈ m.divisors.filter (P r), weight m d := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
  unfold frozenKernel
  dsimp only
  rw [hfiber, Finset.sum_singleton, hT]
  change (∑ m ∈ T, ∑ d ∈ m.divisors, weight m d * _) / _ = _
  rw [Finset.sum_congr rfl hm', Finset.sum_comm]
  simp only [Finset.sum_div, J, T, P, weight]

end AquilaRowCRT

end

section

namespace AquilaRow

open scoped Classical

def sectionBase (N H K R G diff e l n : ℕ) : Prop :=
  n*e ≤ N ∧ K < n*e ∧ (n*e).Coprime H ∧ R ≤ G*(n*e).lcm l ∧
    (n*e).gcd l ≤ G ∧ (n*e).gcd l ∣ diff

private theorem coeff_transfer (n e l m d : ℕ) (hn : n ≠ 0) (he : e ≠ 0) (hl : l ≠ 0) :
    (ArithmeticFunction.moebius n : ℝ) *
      ((d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) / ((n*e).lcm l : ℝ)) =
    ((d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) / ((e : ℝ)*l)) *
      (((ArithmeticFunction.moebius n : ℝ)/n) * ((n*e).gcd l : ℝ)) := by
  have hne := Nat.mul_ne_zero hn he
  have hgp := Nat.gcd_pos_of_pos_right (n*e) (Nat.pos_of_ne_zero hl)
  have hg : (((n*e).gcd l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hgp.ne'
  have hs : (((n*e).lcm l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero hne hl
  have h : (n:ℝ)*e*l = ((n*e).gcd l : ℝ) * ((n*e).lcm l : ℝ) := by
    exact_mod_cast (Nat.gcd_mul_lcm (n*e) l).symm
  have hi : ((n*e).gcd l : ℝ)/((n:ℝ)*e*l) = 1/((n*e).lcm l : ℝ) := by
    rw [h]
    field_simp
  calc
    _ = ((d : ℝ)*(ArithmeticFunction.moebius (m/d) : ℝ)*(ArithmeticFunction.moebius n : ℝ)) *
        (1/((n*e).lcm l : ℝ)) := by ring
    _ = _ := by rw [← hi]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

private theorem product_dvd_of_local {d k l A C : ℕ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hds : d ∣ k.lcm l)
    (ha : k.gcd d ∣ A) (hc : l.gcd d ∣ C) : d ∣ A*C := by
  calc
    d = (d.gcd k).lcm (d.gcd l) := (AquilaRowCRT.gcd_lcm_split hk hl hds).symm
    _ ∣ (d.gcd k)*(d.gcd l) := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    _ ∣ A*C := Nat.mul_dvd_mul (by rwa [Nat.gcd_comm]) (by rwa [Nat.gcd_comm])

theorem section_rewrite {N a q t D H K J R G B₀ B e l : ℕ} {I : Finset ℕ}
    (he : 0 < e) (hl : 0 < l) (hH : a*q ∣ H) (hlat : l.Coprime (a*t))
    (hB : 1 ≤ B₀) (hrI : ∀ r ∈ I, a*q*r < N ∧ a*t*r < N) :
    (∑ n ∈ (Finset.Ioc J N).filter (fun n =>
      sectionBase N H K R G (max q t-min q t) e l n),
      (ArithmeticFunction.moebius n : ℝ) *
        AquilaRowCRT.frozenKernel N a q t D (n*e) l B₀ B I) =
      ∑ r ∈ I.filter (fun r => r.Coprime D), ∑ m ∈ Finset.Ioc B₀ B,
        ∑ d ∈ m.divisors.filter (fun d => d ∣ (N-a*q*r)*(N-a*t*r)),
          ((d : ℝ)*(ArithmeticFunction.moebius (m/d) : ℝ)/((e : ℝ)*l)) *
            (∑ n ∈ (Finset.Ioc J N).filter (fun n =>
              rowAllowed N H J K R G (max q t-min q t) m d (N-a*q*r) (N-a*t*r) e l n),
              ((ArithmeticFunction.moebius n : ℝ)/n)*((n*e).gcd l : ℝ)) := by
  classical
  let diff := max q t-min q t
  let S := (Finset.Ioc J N).filter (sectionBase N H K R G diff e l)
  let Z := I.filter (fun r => r.Coprime D)
  let T := Finset.Ioc B₀ B
  let good := fun (n r m d : ℕ) =>
    m ∣ (n*e).lcm l ∧ (n*e).gcd d ∣ N-a*q*r ∧ l.gcd d ∣ N-a*t*r
  let coeff := fun (m d : ℕ) => (d : ℝ)*(ArithmeticFunction.moebius (m/d) : ℝ)/((e : ℝ)*l)
  let weight := fun (n : ℕ) => ((ArithmeticFunction.moebius n : ℝ)/n)*((n*e).gcd l : ℝ)
  let term := fun (n r m d : ℕ) =>
    if good n r m d then coeff m d * weight n else 0
  have hnterm (n : ℕ) (hn : n ∈ S) :
      (ArithmeticFunction.moebius n : ℝ) * AquilaRowCRT.frozenKernel N a q t D (n*e) l B₀ B I =
      ∑ r ∈ Z, ∑ m ∈ T, ∑ d ∈ m.divisors, term n r m d := by
    obtain ⟨hnI, hb⟩ := Finset.mem_filter.mp hn
    have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hnI).1
    obtain ⟨_, _, hco, _, _, hdiff⟩ := hb
    have hne := Nat.mul_ne_zero hnpos.ne' he.ne'
    rw [AquilaRowCRT.kernel_rewrite hne hl.ne' (hco.coprime_dvd_right hH) hlat hdiff hB
      (fun r hr => ⟨(hrI r hr).1.le, (hrI r hr).2.le⟩), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m ∣ (n*e).lcm l
    · simp only [hm, ite_true, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hkd : (n*e).gcd d ∣ N-a*q*r
      · by_cases hld : l.gcd d ∣ N-a*t*r
        · simpa [term, good, coeff, weight, hm, hkd, hld, Nat.gcd_comm d] using
            coeff_transfer n e l m d hnpos.ne' he.ne' hl.ne'
        · simp [term, good, hm, hld, Nat.gcd_comm d]
      · simp [term, good, hm, hkd, Nat.gcd_comm d]
    · simp [term, good, hm]
  have hsum (r m d : ℕ) (hd : d ∈ m.divisors) :
      (∑ n ∈ S, term n r m d) =
      if d ∣ (N-a*q*r)*(N-a*t*r) then coeff m d *
        (∑ n ∈ (Finset.Ioc J N).filter (fun n =>
          rowAllowed N H J K R G diff m d (N-a*q*r) (N-a*t*r) e l n), weight n)
      else 0 := by
    by_cases hp : d ∣ (N-a*q*r)*(N-a*t*r)
    · simp only [hp, ite_true, Finset.mul_sum]
      have eqs : S.filter (fun n => good n r m d) =
          (Finset.Ioc J N).filter (fun n =>
            rowAllowed N H J K R G diff m d (N-a*q*r) (N-a*t*r) e l n) := by
        ext n
        constructor
        · intro h
          obtain ⟨hs, hgood⟩ := Finset.mem_filter.mp h
          obtain ⟨hi, hb⟩ := Finset.mem_filter.mp hs
          obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hb
          exact Finset.mem_filter.mpr ⟨hi, h1,h2,h3,h4,h5,h6,hgood⟩
        · intro h
          obtain ⟨hi,h1,h2,h3,h4,h5,h6,hgood⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi,h1,h2,h3,h4,h5,h6⟩, hgood⟩
      rw [← eqs]
      symm
      rw [Finset.sum_filter]
    · simp only [hp, ite_false]
      apply Finset.sum_eq_zero
      intro n hn
      have hnI := (Finset.mem_filter.mp hn).1
      have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hnI).1
      have ng : ¬ good n r m d := by
        rintro ⟨hm, ha, hc⟩
        exact hp (product_dvd_of_local (Nat.mul_ne_zero hnpos.ne' he.ne') hl.ne'
          ((Nat.dvd_of_mem_divisors hd).trans hm) ha hc)
      simp [term, ng]
  calc
    _ = ∑ n ∈ S, ∑ r ∈ Z, ∑ m ∈ T, ∑ d ∈ m.divisors, term n r m d :=
      Finset.sum_congr rfl hnterm
    _ = ∑ r ∈ Z, ∑ m ∈ T, ∑ d ∈ m.divisors, ∑ n ∈ S, term n r m d := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      exact hsum r m

end AquilaRow

end

section

namespace AquilaRow
open Finset

noncomputable def mobiusRow (s : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ q ∈ s, ¬q ∣ n then (ArithmeticFunction.moebius n : ℝ) else 0

noncomputable def mobiusPrefix (s : Finset ℕ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, mobiusRow s n

private theorem row_insert (s : Finset ℕ) (p n : ℕ) :
    mobiusRow (insert p s) n = if p ∣ n then 0 else mobiusRow s n := by
  classical
  by_cases h : p ∣ n <;> simp [mobiusRow, h]

private theorem row_prime_mul (s : Finset ℕ) (p n : ℕ) (hp : p.Prime)
    (hps : p ∉ s) (hs : ∀ q ∈ s, q.Prime) :
    mobiusRow s (p*n) = -mobiusRow (insert p s) n := by
  classical
  have hmask : (∀ q ∈ s, ¬q ∣ p*n) ↔ (∀ q ∈ s, ¬q ∣ n) := by
    constructor
    · intro hall q hq hdiv
      exact hall q hq (dvd_mul_of_dvd_right hdiv _)
    · intro hall q hq hdiv
      rcases (hs q hq).dvd_mul.mp hdiv with hqp | hqn
      · have heq : q = p := (Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp hqp
        exact hps (heq ▸ hq)
      · exact hall q hq hqn
  rw [row_insert]
  by_cases hdiv : p ∣ n
  · have hns : ¬Squarefree (p*n) := fun h => (Nat.squarefree_iff_prime_squarefree.mp h p hp)
        (Nat.mul_dvd_mul_left p hdiv)
    simp [hdiv, mobiusRow, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
  · simp only [hdiv, ite_false, mobiusRow, hmask]
    split_ifs with h
    · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hdiv),
          ArithmeticFunction.moebius_apply_prime hp]
      push_cast
      ring
    · simp

private theorem prefix_insert (s : Finset ℕ) (p X : ℕ) (hp : p.Prime)
    (hps : p ∉ s) (hs : ∀ q ∈ s, q.Prime) :
    mobiusPrefix (insert p s) X = mobiusPrefix s X + mobiusPrefix (insert p s) (X/p) := by
  classical
  have him : ((Finset.Icc 1 (X/p)).image fun k => p*k) =
      (Finset.Icc 1 X).filter (fun k => p ∣ k) := by
    ext n
    simp only [mem_image, mem_Icc, mem_filter]
    constructor
    · rintro ⟨k, ⟨hk, hkX⟩, rfl⟩
      exact ⟨⟨by nlinarith [hp.pos], by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hkX⟩,
        dvd_mul_right _ _⟩
    · rintro ⟨⟨hn,hnX⟩, k, rfl⟩
      exact ⟨k, ⟨by by_contra! h; interval_cases k; simp_all,
        (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hnX)⟩, rfl⟩
  have multi : ∑ n ∈ (Finset.Icc 1 X).filter (fun k => p ∣ k), mobiusRow s n =
      -mobiusPrefix (insert p s) (X/p) := by
    rw [← him, sum_image (by intro x _ y _ hh; exact Nat.eq_of_mul_eq_mul_left hp.pos hh)]
    simp only [row_prime_mul s p _ hp hps hs, sum_neg_distrib, mobiusPrefix]
  have hid : mobiusPrefix s X =
      mobiusPrefix (insert p s) X + ∑ n ∈ (Finset.Icc 1 X).filter (fun k => p ∣ k), mobiusRow s n := by
    simp only [mobiusPrefix, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : p ∣ n <;> simp [row_insert, h]
  linarith

end AquilaRow
namespace AquilaRow
open Finset

private theorem div_contract (p X : ℕ) (hp : p.Prime) :
    ((X/p : ℕ) : ℝ)^(53/100:ℝ) ≤ (3/4:ℝ) * (X : ℝ)^(53/100:ℝ) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpow : (4/3 : ℝ) ≤ (p : ℝ)^(53/100:ℝ) := by
    calc
      _ ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
      _ = (2:ℝ)^(1/2:ℝ) := Real.sqrt_eq_rpow _
      _ ≤ (p : ℝ)^(1/2:ℝ) := Real.rpow_le_rpow (by norm_num) hp' (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hprod : ((X/p : ℕ) : ℝ) * (p : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self X p
  have hh := Real.rpow_le_rpow (by positivity) hprod (by norm_num : (0:ℝ) ≤ 53/100)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hh
  nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ ((X/p : ℕ) : ℝ)^(53/100:ℝ) by positivity)]

theorem mobiusPrefix_bound {K : ℝ} (hK : 0 < K)
    (hm : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K * (X : ℝ)^(53/100 : ℝ)) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (X : ℕ) :
    |mobiusPrefix s X| ≤ K * 4^s.card * (X : ℝ)^(53/100 : ℝ) := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty => simpa [mobiusPrefix, mobiusRow] using hm X
  | @insert p s hps ih =>
    have hp : p.Prime := hs p (by simp)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (by simp [hq])
    induction X using Nat.strong_induction_on with
    | ind X rec =>
      by_cases hX : X = 0
      · subst X
        simp [mobiusPrefix, Real.zero_rpow (by norm_num : (53/100:ℝ) ≠ 0)]
      · have hx := rec (X/p) (Nat.div_lt_self (by omega) hp.one_lt)
        have ht := ih hs' X
        have hr := prefix_insert s p X hp hps hs'
        rw [Finset.card_insert_of_notMem hps, pow_succ] at hx ⊢
        rw [hr]
        apply (abs_add_le _ _).trans
        have hcontract := mul_le_mul_of_nonneg_left (div_contract p X hp)
          (show 0 ≤ K * (4:ℝ)^s.card * 4 by positivity)
        linarith [show |mobiusPrefix s X| + |mobiusPrefix (insert p s) (X/p)| ≤
          K*4^s.card*(X:ℝ)^(53/100:ℝ) +
            K*(4^s.card * 4)*((X/p:ℕ):ℝ)^(53/100:ℝ) from add_le_add ht hx]

theorem divisors_card_pow (H : ℕ) (hH : H ≠ 0) :
    (4 : ℝ)^H.primeFactors.card ≤ (H.divisors.card : ℝ)^2 := by
  have hn : 2^H.primeFactors.card ≤ H.divisors.card := by
    rw [Nat.card_divisors hH, ← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hH (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hc : (2 : ℝ)^H.primeFactors.card ≤ H.divisors.card := by exact_mod_cast hn
  calc
    _ = ((2:ℝ)^H.primeFactors.card)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    _ ≤ _ := by gcongr

private theorem row_primeFactors {n H : ℕ} (hn : n ≠ 0) (hH : H ≠ 0) :
    mobiusRow H.primeFactors n = if n.Coprime H then (ArithmeticFunction.moebius n : ℝ) else 0 := by
  have heq : (∀ p ∈ H.primeFactors, ¬p ∣ n) ↔ n.Coprime H := by
    rw [← Nat.disjoint_primeFactors hn hH, Finset.disjoint_left]
    constructor
    · intro hh p hpn hpH
      exact hh p hpH (Nat.dvd_of_mem_primeFactors hpn)
    · intro hh p hpH hpn
      exact hh (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpH, hpn, hn⟩) hpH
  unfold mobiusRow
  split_ifs <;> tauto

theorem mobiusCoprimePrefix {K : ℝ} (hK : 0 < K)
    (hm : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K * (X : ℝ)^(53/100 : ℝ)) (H X : ℕ) (hH : H ≠ 0) :
    |∑ n ∈ (Finset.Icc 1 X).filter (fun n => n.Coprime H), (ArithmeticFunction.moebius n : ℝ)| ≤
      K * (H.divisors.card : ℝ)^2 * (X : ℝ)^(53/100 : ℝ) := by
  have hp := mobiusPrefix_bound hK hm H.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) X
  rw [Finset.sum_filter]
  have heq : mobiusPrefix H.primeFactors X = ∑ n ∈ Finset.Icc 1 X,
      if n.Coprime H then (ArithmeticFunction.moebius n : ℝ) else 0 :=
    Finset.sum_congr rfl fun n hn => row_primeFactors (by have := (Finset.mem_Icc.mp hn).1; omega) hH
  rw [← heq]
  apply hp.trans
  gcongr
  exact divisors_card_pow H hH

end AquilaRow
namespace AquilaRow
open Finset

private theorem discreteAbel (f : ℕ → ℝ) (L U : ℕ) (hLU : L ≤ U) :
    let S := fun X => ∑ n ∈ Finset.Icc 1 X, f n
    ∑ n ∈ Finset.Ioc L U, f n / n =
      S U / (U + 1 : ℝ) - S L / (L + 1 : ℝ) +
      ∑ n ∈ Finset.Ioc L U, S n * (1/(n:ℝ) - 1/(n+1:ℝ)) := by
  dsimp only
  induction U, hLU using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Finset.sum_Ioc_succ_top hb, Finset.sum_Ioc_succ_top hb, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ b+1)]
    push_cast
    ring

theorem abelTailBound (f : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, f n| ≤ D*(X:ℝ)^(53/100:ℝ))
    (L U : ℕ) (hL : 1 ≤ L) (hLU : L ≤ U) :
    |∑ n ∈ Finset.Ioc L U, f n / n| ≤ D * (L:ℝ)^(-(47/100:ℝ)) * (3 + Real.log U) := by
  let S := fun X => ∑ n ∈ Finset.Icc 1 X, f n
  let E := D*(L:ℝ)^(-(47/100:ℝ))
  have epos : 0 ≤ E := by dsimp [E]; positivity
  have frac {n : ℕ} (hn : L ≤ n) : |S n| / n ≤ E := by
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    calc
      _ ≤ D*(n:ℝ)^(53/100:ℝ)/n := by gcongr; exact h _
      _ = D*(n:ℝ)^(-(47/100:ℝ)) := by
        rw [show -(47/100:ℝ) = 53/100-1 by norm_num, Real.rpow_sub_one hn'.ne']
        ring
      _ ≤ E := by
        apply mul_le_mul_of_nonneg_left _ hD
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0<L))
          (by exact_mod_cast hn) (by norm_num)
  have edge {n : ℕ} (hn : L ≤ n) : |S n / (n+1:ℝ)| ≤ E := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ)<n+1)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by exact_mod_cast (by omega : 0<n))
      (by linarith)).trans (frac hn)
  have hterm {n : ℕ} (hn : n ∈ Finset.Ioc L U) :
      |S n * (1/(n:ℝ) - 1/(n+1:ℝ))| ≤ E * (n:ℝ)⁻¹ := by
    have hn' : (0:ℝ) < n := by exact_mod_cast (by obtain ⟨_, _⟩ := Finset.mem_Ioc.mp hn; omega : 0<n)
    have hs : 1/(n:ℝ) - 1/(n+1:ℝ) = (1/(n:ℝ))*(1/(n+1:ℝ)) := by field_simp; ring
    rw [hs, abs_mul, abs_of_nonneg (show 0 ≤ (1/(n:ℝ))*(1/(n+1:ℝ)) by positivity), ← mul_assoc, ← div_eq_mul_one_div (|S n|) (n:ℝ)]
    apply mul_le_mul (frac (Finset.mem_Ioc.mp hn).1.le) _ (by positivity) epos
    simpa only [one_div] using (one_div_le_one_div_of_le hn' (by linarith : (n:ℝ) ≤ n + 1))
  have htotal : |∑ n ∈ Finset.Ioc L U, S n * (1/(n:ℝ) - 1/(n+1:ℝ))| ≤
      E*(1+Real.log U) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ n ∈ Finset.Ioc L U, E*(n:ℝ)⁻¹ := Finset.sum_le_sum fun _ hx => hterm hx
      _ = E * ∑ n ∈ Finset.Ioc L U, (n:ℝ)⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ E * ∑ n ∈ Finset.Icc 1 U, (n:ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ epos
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hk
          exact Finset.mem_Icc.mpr ⟨by omega,h2⟩
        · intros; positivity
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ epos
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
          harmonic_le_one_add_log U
  rw [discreteAbel f L U hLU]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  change |S U / _| + |S L / _| + _ ≤ E*(3+Real.log U)
  linarith [edge hLU, edge (le_refl L), htotal]

theorem mobiusCoprimeHarmonicTail {K : ℝ} (hK : 0 < K)
    (hm : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K * (X : ℝ)^(53/100 : ℝ)) (H L U : ℕ) (hH : H ≠ 0) (hL : 1 ≤ L) (hLU : L ≤ U) :
    |∑ n ∈ (Finset.Ioc L U).filter (fun n => n.Coprime H), (ArithmeticFunction.moebius n : ℝ)/n| ≤
      K * (H.divisors.card : ℝ)^2 * (L:ℝ)^(-(47/100:ℝ)) * (3 + Real.log U) := by
  let f (n : ℕ) : ℝ := if n.Coprime H then (ArithmeticFunction.moebius n : ℝ) else 0
  have hp (X : ℕ) : |∑ n ∈ Finset.Icc 1 X, f n| ≤ K*(H.divisors.card:ℝ)^2*(X:ℝ)^(53/100:ℝ) := by
    simpa [f, Finset.sum_filter] using mobiusCoprimePrefix hK hm H X hH
  convert abelTailBound f (by positivity) hp L U hL hLU using 2
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  dsimp [f]
  split_ifs <;> simp

end AquilaRow

end

section

namespace AquilaRow
open Finset

private theorem harmonicNoLower (H U : ℕ) :
    |∑ n ∈ (Finset.Ioc 0 U).filter (fun n => n.Coprime H), (ArithmeticFunction.moebius n : ℝ)/n| ≤
      1 + Real.log (max 1 U : ℕ) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ (Finset.Ioc 0 U).filter (fun n => n.Coprime H), (n:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro n hn
      rw [abs_div, abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)]
      simp only [← one_div (n:ℝ)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    _ ≤ ∑ n ∈ Finset.Icc 1 (max 1 U), (n:ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
      · intros; positivity
    _ ≤ _ := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log (max 1 U)

private theorem harmonicClamped {K : ℝ} (hK : 0 < K)
    (hm : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K * (X : ℝ)^(53/100 : ℝ)) (H L U : ℕ) (hH : H ≠ 0) (hLU : L ≤ U) :
    |∑ n ∈ (Finset.Ioc L U).filter (fun n => n.Coprime H), (ArithmeticFunction.moebius n : ℝ)/n| ≤
      K * (H.divisors.card : ℝ)^2 * ((max 1 L : ℕ):ℝ)^(-(47/100:ℝ)) *
        (3 + Real.log (max 1 U : ℕ)) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hK1 : 1 ≤ K := by simpa using hm 1
    have hτ : (1:ℝ) ≤ H.divisors.card := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hH⟩)
    have hD : 1 ≤ K * (H.divisors.card : ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hK1 (sq_nonneg (H.divisors.card:ℝ))]
    have hlog : 0 ≤ Real.log (max 1 U : ℕ) := Real.log_nonneg (by exact_mod_cast (le_max_left 1 U))
    simp only [max_eq_left (Nat.zero_le 1), Nat.cast_one, Real.one_rpow, mul_one]
    apply (harmonicNoLower H U).trans
    nlinarith [mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ 3+Real.log (max 1 U : ℕ))]
  · have hl1 : 1 ≤ L := hL
    simpa only [max_eq_right hl1, max_eq_right (hl1.trans hLU)] using
      mobiusCoprimeHarmonicTail hK hm H L U hH hL hLU

private theorem floorPower (a u : ℕ) (ha : 1 ≤ a) (hu : 1 ≤ u) :
    (u:ℝ)⁻¹ * ((max 1 (a/u) : ℕ):ℝ)^(-(47/100:ℝ)) ≤ 2*(a:ℝ)^(-(47/100:ℝ)) := by
  let v := max 1 (a/u)
  have hv : 1 ≤ v := le_max_left _ _
  have hh : a ≤ (2*u)*v := by
    have h := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self (a/u))
    have hg : a/u+1 ≤ 2*v := by dsimp [v]; omega
    nlinarith [Nat.mul_le_mul_right u hg]
  have hreal : (a:ℝ)/2 ≤ (u:ℝ)*(v:ℝ) := by
    have h' : (a:ℝ) ≤ 2*u*(v:ℝ) := by exact_mod_cast hh
    linarith
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  calc
    _ ≤ (u:ℝ)^(-(47/100:ℝ)) * (v:ℝ)^(-(47/100:ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hu' (by norm_num)
    _ = ((u:ℝ)*v)^(-(47/100:ℝ)) := (Real.mul_rpow (by positivity) (by positivity)).symm
    _ ≤ ((a:ℝ)/2)^(-(47/100:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hreal (by norm_num)
    _ = (a:ℝ)^(-(47/100:ℝ)) * (2:ℝ)^(47/100:ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
    _ ≤ 2 * (a:ℝ)^(-(47/100:ℝ)) := by
      rw [mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (47/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

theorem gcdFiberHarmonicTail {K : ℝ} (hK : 0 < K)
    (hm : ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤
      K * (X : ℝ)^(53/100 : ℝ)) {J a b T u H : ℕ}
    (hJ : 1 ≤ J) (ha : J ≤ a) (hab : a ≤ b)
    (hT : 0 < T) (hH : 0 < H) (hu : 0 < u) (huT : u ∣ T) (huH : u.Coprime H) :
    |∑ n ∈ (Finset.Ioc a b).filter (fun n => n.gcd T = u ∧ n.Coprime H),
      (ArithmeticFunction.moebius n : ℝ)/n| ≤
      2*K*((T*H).divisors.card:ℝ)^2*(J:ℝ)^(-(47/100:ℝ))*(3+Real.log b) := by
  let D := K*((T*H).divisors.card:ℝ)^2
  let B := 3 + Real.log (max 1 (b/u) : ℕ)
  let V := ((max 1 (a/u) : ℕ):ℝ)^(-(47/100:ℝ))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    have := Real.log_nonneg (show (1:ℝ) ≤ (max 1 (b/u):ℕ) by exact_mod_cast le_max_left 1 (b/u))
    linarith
  have hB' : B ≤ 3+Real.log b := by
    dsimp [B]
    gcongr
    · exact_mod_cast (by have := Nat.div_le_self b u; omega : max 1 (b/u) ≤ b)
  have hu' : |(ArithmeticFunction.moebius u : ℝ) / u| ≤ (u:ℝ)⁻¹ := by
    rw [abs_div, abs_of_nonneg (show 0 ≤ (u:ℝ) by positivity), ← one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=u)) (by positivity)
  have hpow : (u:ℝ)⁻¹ * V ≤ 2*(J:ℝ)^(-(47/100:ℝ)) := by
    apply (floorPower a u (hJ.trans ha) hu).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < J)) (by exact_mod_cast ha) (by norm_num)
  rw [gcd_fiber_sum hu huT huH, abs_mul]
  calc
    _ ≤ (u:ℝ)⁻¹*(D*V*B) := mul_le_mul hu' (harmonicClamped hK hm _ _ _ (by positivity)
      (Nat.div_le_div_right hab)) (abs_nonneg _) (by positivity)
    _ = D*((u:ℝ)⁻¹*V)*B := by ring
    _ ≤ D*(2*(J:ℝ)^(-(47/100:ℝ)))*(3+Real.log b) := by gcongr
    _ = _ := by dsimp [D]; ring

end AquilaRow

end

section

namespace AquilaRow
open Finset
open scoped Classical

private theorem fiberUniform {M D : ℝ} (hM : 0 < M)
    (hm : ∀ x : ℕ, |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤
      M * (x:ℝ)^(53/100:ℝ)) {N J T H : ℕ}
    (hN : 1 ≤ N) (hJ : 1 ≤ J) (hT : 0<T) (hH : 0<H)
    (hτ : ((T*H).divisors.card:ℝ) ≤ D) {u : ℕ} (hu : u ∈ T.divisors)
    (a b : ℕ) (ha : J ≤ a) (hb : b ≤ N) :
    |∑ n ∈ (Finset.Ioc a b).filter (fun n => n.gcd T = u ∧ n.Coprime H),
      (ArithmeticFunction.moebius n : ℝ) / n| ≤
      2*M*D^2*(J:ℝ)^(-(47/100:ℝ))*(3+Real.log N) := by
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans hτ
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hpos : 0 ≤ 2*M*D^2*(J:ℝ)^(-(47/100:ℝ))*(3+Real.log N) := by positivity
  by_cases hab : a ≤ b
  · by_cases huH : u.Coprime H
    · have hu0 : 0 < u := Nat.pos_of_mem_divisors hu
      have hh := gcdFiberHarmonicTail hM hm hJ ha hab hT hH hu0 (Nat.dvd_of_mem_divisors hu) huH
      apply hh.trans
      have hposb : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0<b)
      have hlb := Real.log_nonneg (by exact_mod_cast (by omega : 1≤b) : (1:ℝ) ≤ b)
      gcongr
    · have he : (Finset.Ioc a b).filter (fun n => n.gcd T = u ∧ n.Coprime H) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        rintro n hn ⟨heq, hc⟩
        exact huH (hc.coprime_dvd_left (heq ▸ Nat.gcd_dvd_left n T))
      simpa only [he, Finset.sum_empty, abs_zero] using hpos
  · simpa [Finset.Ioc_eq_empty_of_le (by omega : b≤a)] using hpos

theorem sectionTail {N H J K R G diff m d A C e l : ℕ} {Kμ D : ℝ}
    (hK : 0 < Kμ)
    (hm : ∀ x : ℕ, |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤
      Kμ * (x:ℝ)^(53/100:ℝ))
    (hN : 4 ≤ N) (hH : 0 < H) (hHs : H ≤ N^2) (hJ : 1 ≤ J)
    (hmpos : 0 < m) (hmN : m ≤ N) (he : 0 < e) (hl : 0 < l) (hlN : l ≤ N)
    (hG : 0 < G) (hR : 0 < R) (hd : d ∣ m)
    (hD : ∀ n : ℕ, 0 < n → n ≤ N^10 → (n.divisors.card:ℝ) ≤ D) :
    |∑ n ∈ (Finset.Ioc J N).filter (fun n => rowAllowed N H J K R G diff m d A C e l n),
      ((ArithmeticFunction.moebius n : ℝ)/n) * ((n*e).gcd l : ℝ)| ≤
      2*Kμ*D^3*(G:ℝ)*(J:ℝ)^(-(47/100:ℝ))*(3+Real.log N) := by
  have h1 : 1 ≤ N := by omega
  have hs : l*m ≤ N^2 := by simpa [pow_two] using Nat.mul_le_mul hlN hmN
  have hs' : (l*m)*H ≤ N^4 := by
    simpa [show N^4=N^2*N^2 by ring] using Nat.mul_le_mul hs hHs
  have hτ := hD (l*m) (Nat.mul_pos hl hmpos) (hs.trans (Nat.pow_le_pow_right h1 (by decide : 2 ≤ 10)))
  have hτ' := hD (l*m*H) (by positivity) (hs'.trans (Nat.pow_le_pow_right h1 (by decide : 4 ≤ 10)))
  have hdpos : 0 ≤ D := (Nat.cast_nonneg _).trans hτ
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast h1)
  let E := 2*Kμ*D^2*(J:ℝ)^(-(47/100:ℝ))*(3+Real.log N)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpart := partition_bound (N:=N) (H:=H) (J:=J) (K:=K) (R:=R) (G:=G) (diff:=diff)
    (d:=d) (A:=A) (C:=C) (e:=e) (l:=l) (E:=E) hmpos he hl hG hR hd hE
    (fun u hu a b ha hb => fiberUniform hK hm h1 hJ (Nat.mul_pos hl hmpos) hH hτ' hu a b ha hb)
  calc
    _ ≤ ((l*m).divisors.card:ℝ)*((G:ℝ)*E) := hpart
    _ ≤ D*((G:ℝ)*E) := mul_le_mul_of_nonneg_right hτ (by positivity)
    _ = _ := by dsimp [E]; ring

end AquilaRow

end

section

namespace AquilaOuter

theorem weight_le_divisor_count (n : ℕ) (D : Finset ℕ) (hD : D ⊆ n.divisors) :
    |∑ d ∈ D, (ArithmeticFunction.moebius d : ℝ) *
      (ArithmeticFunction.moebius (n / d) : ℝ)| ≤ (n.divisors.card : ℝ) := by
  calc
    _ ≤ ∑ d ∈ D, |(ArithmeticFunction.moebius d : ℝ) *
      (ArithmeticFunction.moebius (n / d) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ D, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      have h₁ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have h₂ : |(ArithmeticFunction.moebius (n / d) : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n / d))
      rw [abs_mul]
      simpa using mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ ≤ _ := by simpa using (show (D.card : ℝ) ≤ n.divisors.card by
                    exact_mod_cast Finset.card_le_card hD)

theorem q_card_mul (N a R : ℕ) (ha : 1 ≤ a) (Q : Finset ℕ)
    (hQ : Q ⊆ Finset.Icc 1 ((N-1)/(a*R))) : Q.card * R ≤ N := by
  have hc := Finset.card_le_card hQ
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hr : R ≤ a*R := by simpa using Nat.mul_le_mul_right R ha
  calc
    Q.card * R ≤ ((N-1)/(a*R)) * (a*R) := Nat.mul_le_mul hc hr
    _ ≤ N-1 := Nat.div_mul_le_self _ _
    _ ≤ N := Nat.sub_le _ _

theorem row_card (I : Finset ℕ) (R : ℕ) (hI : I ⊆ Finset.Ico R (2*R)) :
    I.card ≤ R := by
  have hc := Finset.card_le_card hI
  rw [Nat.card_Ico] at hc
  omega

private theorem sum_le_card_mul (S : Finset ℕ) (f : ℕ → ℝ) (W : ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ W) : |∑ i ∈ S, f i| ≤ (S.card : ℝ) * W := by
  calc
    _ ≤ ∑ i ∈ S, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, W := Finset.sum_le_sum hf
    _ = _ := by simp

theorem outer_budget (N R : ℕ) (hR : 0 < R)
    (Q : Finset ℕ) (T V : ℕ → Finset ℕ)
    (I : ℕ → ℕ → ℕ → ℕ → Finset ℕ) (A : ℕ → ℕ → ℝ)
    (F : ℕ → ℕ → ℕ → ℕ → ℝ) (J Z : ℝ)
    (hJ : 0 ≤ J) (hZ : 0 ≤ Z) (hQ : Q.card * R ≤ N)
    (hqn : ∀ q ∈ Q, q ≤ N) (hT : ∀ q ∈ Q, T q ⊆ Q)
    (hV : ∀ q ∈ Q, V q ⊆ q.divisors)
    (hτ : ∀ n ≤ N, (n.divisors.card : ℝ) ≤ J)
    (hA : ∀ q ∈ Q, ∀ v ∈ V q, |A q v| ≤ ((q/v).divisors.card : ℝ))
    (hI : ∀ q ∈ Q, ∀ t ∈ T q, ∀ v ∈ V q, ∀ z ∈ V t,
      I q t v z ⊆ Finset.Ico R (2*R))
    (hF : ∀ q ∈ Q, ∀ t ∈ T q, ∀ v ∈ V q, ∀ z ∈ V t,
      |F q t v z| ≤ Z * ((I q t v z).card : ℝ)) :
    |∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ V q, ∑ z ∈ V t,
      A q v * A t z * F q t v z| ≤ (N:ℝ)^2 / (R:ℝ) * J^4 * Z := by
  have hv (q : ℕ) (hq : q ∈ Q) : ((V q).card : ℝ) ≤ J :=
    (by exact_mod_cast Finset.card_le_card (hV q hq) :
      ((V q).card : ℝ) ≤ (q.divisors.card : ℝ)) |>.trans (hτ q (hqn q hq))
  have ha (q : ℕ) (hq : q ∈ Q) (v : ℕ) (hv' : v ∈ V q) : |A q v| ≤ J :=
    (hA q hq v hv').trans (hτ _ ((Nat.div_le_self _ _).trans (hqn q hq)))
  let W : ℝ := J * J * (Z * R)
  have hw : 0 ≤ W := by dsimp [W]; positivity
  have hterm (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q)
      (v : ℕ) (hv' : v ∈ V q) (z : ℕ) (hz : z ∈ V t) :
      |A q v * A t z * F q t v z| ≤ W := by
    have htz := hT q hq ht
    have hi : ((I q t v z).card : ℝ) ≤ R := by
      exact_mod_cast row_card _ _ (hI q hq t ht v hv' z hz)
    have hf := (hF q hq t ht v hv' z hz).trans (mul_le_mul_of_nonneg_left hi hZ)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (ha q hq v hv') (ha t htz z hz) (abs_nonneg _) hJ)
      hf (abs_nonneg _) (mul_nonneg hJ hJ)
  have hzsum (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q)
      (v : ℕ) (hv' : v ∈ V q) :
      |∑ z ∈ V t, A q v * A t z * F q t v z| ≤ J * W :=
    (sum_le_card_mul _ _ _ (hterm q hq t ht v hv')).trans
      (mul_le_mul_of_nonneg_right (hv t (hT q hq ht)) hw)
  have hvsum (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q) :
      |∑ v ∈ V q, ∑ z ∈ V t, A q v * A t z * F q t v z| ≤ J * (J * W) :=
    (sum_le_card_mul _ _ _ (hzsum q hq t ht)).trans
      (mul_le_mul_of_nonneg_right (hv q hq) (mul_nonneg hJ hw))
  have htsum (q : ℕ) (hq : q ∈ Q) :
      |∑ t ∈ T q, ∑ v ∈ V q, ∑ z ∈ V t, A q v * A t z * F q t v z| ≤
      (Q.card : ℝ) * (J * (J * W)) := by
    apply (sum_le_card_mul _ _ _ (hvsum q hq)).trans
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hJ (mul_nonneg hJ hw))
    exact_mod_cast Finset.card_le_card (hT q hq)
  have hc : (Q.card : ℝ) * R ≤ N := by exact_mod_cast hQ
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hqr : (Q.card : ℝ)^2 * R ≤ (N:ℝ)^2 / R := by
    apply (le_div_iff₀ hr).mpr
    calc
      _ = ((Q.card : ℝ) * R)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hc 2
  calc
    _ ≤ (Q.card : ℝ) * ((Q.card : ℝ) * (J * (J * W))) :=
      sum_le_card_mul _ _ _ htsum
    _ = (Q.card : ℝ)^2 * R * (J^4 * Z) := by dsimp [W]; ring
    _ ≤ (N:ℝ)^2 / R * (J^4 * Z) :=
      mul_le_mul_of_nonneg_right hqr (mul_nonneg (pow_nonneg hJ 4) hZ)
    _ = _ := by ring

end AquilaOuter

end

section

namespace AquilaAbsorb

theorem cutoff_budget (N : ℕ) (hN : 1 ≤ N) :
    let X := (N : ℝ)
    let G := ⌊X ^ (1/10000 : ℝ)⌋₊
    let B := ⌊X ^ (21/200000 : ℝ)⌋₊
    let J := ⌊X ^ (1/2000 : ℝ)⌋₊
    (G : ℝ) * (B : ℝ) * (J : ℝ) ^ (-(47/100 : ℝ)) ≤
      ((2 : ℝ) ^ (-(47/100 : ℝ)))⁻¹ * X ^ (-(3/100000 : ℝ)) := by
  dsimp only
  let X := (N : ℝ)
  let T := X ^ (1/2000 : ℝ)
  have hx : 1 ≤ X := by dsimp [X]; exact_mod_cast hN
  have hx0 : 0 < X := by linarith
  have ht : 1 ≤ T := Real.one_le_rpow hx (by norm_num)
  have hj1 : (1 : ℕ) ≤ ⌊T⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using ht)
  have hjr : (1 : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast hj1
  have htj : T / 2 ≤ (⌊T⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one T]
  have hTpos : 0 < T := by linarith
  have hj := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < T/2) htj
    (by norm_num : -(47/100 : ℝ) ≤ 0)
  rw [Real.div_rpow hTpos.le (by norm_num : (0:ℝ) ≤ 2)] at hj
  have hgb := mul_le_mul (Nat.floor_le (Real.rpow_nonneg hx0.le (1/10000 : ℝ)))
    (Nat.floor_le (Real.rpow_nonneg hx0.le (21/200000 : ℝ)))
    (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
  have h := mul_le_mul hgb hj (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  change _ ≤ ((2 : ℝ) ^ (-(47/100 : ℝ)))⁻¹ * X ^ (-(3/100000 : ℝ))
  refine h.trans_eq ?_
  dsimp only [T]
  rw [← Real.rpow_mul hx0.le, div_eq_mul_inv, ← Real.rpow_add hx0]
  calc
    _ = ((2 : ℝ) ^ (-(47/100 : ℝ)))⁻¹ *
        (X ^ ((1/10000 : ℝ) + 21/200000) * X ^ ((1/2000 : ℝ) * -(47/100))) := by ring
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num

theorem uniform_tau_log (l k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ D : ℝ, 1 ≤ D ∧ (∀ n ≤ N^10, (n.divisors.card : ℝ) ≤ D) ∧
        (3 + Real.log (N : ℝ))^l * D^k ≤ C * (N : ℝ)^(1/200000 : ℝ) := by
  let δ : ℝ := 1 / (200000 * ((l : ℝ) + (k : ℝ) + 1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C, hC, hτ⟩ := GouDivisorBound.count_bound (show 0 < δ/10 by positivity)
  have hC' : 1 ≤ 1+C := by linarith
  have hLC : 0 < 3 + 1/δ := by positivity
  refine ⟨(3 + 1/δ)^l * (1+C)^k, by positivity, ?_⟩
  intro N hN
  let X := (N : ℝ)
  have hx : 1 ≤ X := by dsimp [X]; exact_mod_cast hN
  have hx0 : 0 < X := by linarith
  have hxd : 1 ≤ X^δ := Real.one_le_rpow hx hd.le
  have hxd0 : 0 ≤ X^δ := Real.rpow_nonneg hx0.le _
  refine ⟨(1+C)*X^δ, one_le_mul_of_one_le_of_one_le hC' hxd, ?_, ?_⟩
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
      positivity
    have hn' : (n : ℝ) ≤ X^10 := by dsimp [X]; exact_mod_cast hn
    calc
      _ ≤ C * (n : ℝ)^(δ/10) := hτ n hn0
      _ ≤ C * (X^(10:ℕ))^(δ/10) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn' (by positivity)) hC.le
      _ = C * X^δ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        rw [show ((10 : ℕ) : ℝ) * (δ/10) = δ by push_cast; ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hxd0
  · change (3 + Real.log X)^l * ((1+C)*X^δ)^k ≤ _ * X^_
    have hlog := Real.log_le_rpow_div hx0.le hd
    have hlog' : 3 + Real.log X ≤ (3 + 1/δ) * X^δ := by
      rw [div_eq_mul_inv] at hlog
      rw [one_div]
      nlinarith
    have hdBound : δ * ((l:ℝ) + (k:ℝ)) ≤ 1/200000 := by
      dsimp [δ]
      have hp : 0 < 200000 * ((l : ℝ) + k + 1) := by positivity
      field_simp
      linarith
    calc
      _ ≤ ((3 + 1/δ)*X^δ)^l * ((1+C)*X^δ)^k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) hlog' _) (by positivity)
      _ = ((3 + 1/δ)^l * (1+C)^k) * ((X^δ)^l * (X^δ)^k) := by
        rw [mul_pow, mul_pow]; ring
      _ = ((3 + 1/δ)^l * (1+C)^k) * X^(δ*((l:ℝ)+(k:ℝ))) := by
        rw [← Real.rpow_natCast (X^δ) l, ← Real.rpow_natCast (X^δ) k,
          ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0, mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hdBound) (by positivity)

theorem absorb (l k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ D : ℝ, 1 ≤ D ∧ (∀ n ≤ N^10, (n.divisors.card : ℝ) ≤ D) ∧
        let X := (N : ℝ)
        let G := ⌊X ^ (1/10000 : ℝ)⌋₊
        let B := ⌊X ^ (21/200000 : ℝ)⌋₊
        let J := ⌊X ^ (1/2000 : ℝ)⌋₊
        (G : ℝ) * (B : ℝ) * (J : ℝ) ^ (-(47/100 : ℝ)) *
          (3 + Real.log X)^l * D^k ≤ C * X^(-(1/40000 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := uniform_tau_log l k
  let A := ((2 : ℝ) ^ (-(47/100 : ℝ)))⁻¹
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A*C, mul_pos hA hC, ?_⟩
  intro N hN
  obtain ⟨D, hD, hτ, hlog⟩ := h N hN
  refine ⟨D, hD, hτ, ?_⟩
  dsimp only
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0 : ℝ) < N := by linarith
  have hlog0 : 0 ≤ (3 + Real.log (N:ℝ))^l * D^k := by
    apply mul_nonneg
    · exact pow_nonneg (by linarith [Real.log_nonneg hx]) _
    · exact pow_nonneg (by linarith) _
  have hf := mul_le_mul (cutoff_budget N hN) hlog hlog0
    (mul_nonneg hA.le (Real.rpow_nonneg hx0.le _))
  rw [mul_assoc _ ((3 + Real.log (N:ℝ))^l) (D^k)]
  refine hf.trans_eq ?_
  change (A * (N:ℝ)^(-(3/100000 : ℝ))) * (C * (N:ℝ)^(1/200000 : ℝ)) = _
  rw [mul_mul_mul_comm, ← Real.rpow_add hx0]
  norm_num

end AquilaAbsorb

end

section

namespace AquilaRow

theorem weighted_sum_bound {ι : Type*} (s : Finset ι) (f w : ι → ℝ) {C : ℝ}
    (h : ∀ i ∈ s, |f i| ≤ w i * C) :
    |∑ i ∈ s, f i| ≤ (∑ i ∈ s, w i)*C := by
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

theorem section_budget {I : Finset ℕ} {B₀ B e l : ℕ} {D U : ℝ}
    (P : ℕ → ℕ) (Z : ℕ → ℕ → ℕ → ℝ) (he : 0 < e) (hl : 0 < l)
    (hU : 0 ≤ U) (hP : ∀ r ∈ I, P r ≠ 0 ∧ ((P r).divisors.card : ℝ) ≤ D)
    (hZ : ∀ r ∈ I, ∀ m ∈ Finset.Ioc B₀ B, ∀ d ∈ m.divisors.filter (fun d => d ∣ P r),
        |Z r m d| ≤ U) :
    |∑ r ∈ I, ∑ m ∈ Finset.Ioc B₀ B, ∑ d ∈ m.divisors.filter (fun d => d ∣ P r),
      ((d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) / ((e:ℝ)*(l:ℝ))) * Z r m d| ≤
      (I.card : ℝ) * ((B:ℝ)*D*(U/((e:ℝ)*(l:ℝ)))) := by
  classical
  have hden : 0 ≤ (e:ℝ)*(l:ℝ) := by positivity
  have hs : Finset.Ioc B₀ B ⊆ Finset.Icc 1 B := by
    intro n hn
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,h2⟩
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hconstant (c : ℝ) : (I.card:ℝ)*c = ∑ _r ∈ I, c := by simp
  rw [hconstant]
  apply Finset.sum_le_sum
  intro r hr
  let E := U / ((e:ℝ)*(l:ℝ))
  have hE : 0 ≤ E := div_nonneg hU hden
  have hc : (∑ m ∈ Finset.Ioc B₀ B, ∑ d ∈ m.divisors.filter (fun d => d ∣ P r), (d:ℝ))
      ≤ (B:ℝ)*D := by
    have hh := aquila_row_divisors_le (Finset.Ioc B₀ B) B (P r) (hP r hr).1 hs
    exact (show (∑ m ∈ Finset.Ioc B₀ B, ∑ d ∈ m.divisors.filter (fun d => d ∣ P r), (d:ℝ))
      ≤ (B:ℝ)*((P r).divisors.card:ℝ) by
        have hz := (Nat.cast_le (α := ℝ)).mpr hh
        push_cast at hz
        exact hz).trans
      (mul_le_mul_of_nonneg_left (hP r hr).2 (by positivity))
  refine (weighted_sum_bound _ _ _ (C := E) (fun m hm => ?_)).trans
    (mul_le_mul_of_nonneg_right hc hE)
  apply weighted_sum_bound
  intro d hd
  have hmu : |(ArithmeticFunction.moebius (m/d) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=m/d)
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hden, abs_of_nonneg (show 0 ≤ (d:ℝ) by positivity)]
  calc
    _ ≤ ((d:ℝ)*1/((e:ℝ)*(l:ℝ))) * U :=
      mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmu (by positivity)) hden)
        (hZ r hr m hm d hd) (abs_nonneg _) (by positivity)
    _ = _ := by dsimp [E]; ring

theorem harmonic_subsum (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    (∑ i ∈ S, (i:ℝ)⁻¹) ≤ 1 + Real.log N := by
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 N, (i:ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)
    _ ≤ _ := by simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
                  using harmonic_le_one_add_log N

end AquilaRow

end

section

namespace AquilaRow

open scoped Classical

theorem swap_double {ι : Type*} (X : Finset ℕ) (Y : Finset ι)
    (P : ℕ → ℕ → Prop) (Q : ℕ → ℕ → ι → Prop)
    (f : ℕ → ℕ → ι → ℝ) (s : ℕ → ℝ) (t : ℕ → ι → ℝ) :
    (∑ x ∈ (X.product X).filter (fun x => P x.1 x.2),
      ∑ y ∈ Y.filter (fun y => Q x.1 x.2 y),
        (s x.1 * t x.2 y) * f x.1 x.2 y) =
    ∑ e ∈ X, ∑ y ∈ Y, t e y *
      ∑ n ∈ X.filter (fun n => P n e ∧ Q n e y), s n * f n e y := by
  classical
  let term := fun n e y => if P n e ∧ Q n e y then (s n * t e y)*f n e y else 0
  calc
    _ = ∑ n ∈ X, ∑ e ∈ X, ∑ y ∈ Y, term n e y := by
      rw [Finset.sum_filter]
      change (∑ x ∈ X ×ˢ X, if P x.1 x.2 then
        ∑ y ∈ Y.filter (fun y => Q x.1 x.2 y), (s x.1*t x.2 y)*f x.1 x.2 y else 0) = _
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro e _
      by_cases hp : P n e
      · simp only [hp, if_true, term, true_and, Finset.sum_filter]
      · simp [hp, term]
    _ = ∑ e ∈ X, ∑ y ∈ Y, ∑ n ∈ X, term n e y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun e _ => Finset.sum_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      dsimp only [term]
      split_ifs <;> ring

theorem triple_harmonic_budget {N : ℕ} (X : Finset ℕ) (Y : Finset (ℕ × ℕ))
    (hX : X ⊆ Finset.Icc 1 N) (hY : Y ⊆ X.product X)
    (F : ℕ → ℕ × ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hF : ∀ e ∈ X, ∀ y ∈ Y, |F e y| ≤
      ((e:ℝ)⁻¹ * ((y.1:ℝ)⁻¹ * (y.2:ℝ)⁻¹))*M) :
    |∑ e ∈ X, ∑ y ∈ Y, F e y| ≤ (1+Real.log N)^3 * M := by
  classical
  let Z : ℝ := ∑ i ∈ X, (i:ℝ)⁻¹
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  have hZle : Z ≤ 1 + Real.log N := harmonic_subsum N X hX
  have hYw : (∑ y ∈ Y, (y.1:ℝ)⁻¹*(y.2:ℝ)⁻¹) ≤ Z*Z := by
    calc
      _ ≤ ∑ y ∈ X.product X, (y.1:ℝ)⁻¹*(y.2:ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hY (by intros; positivity)
      _ = _ := by
        change (∑ y ∈ X ×ˢ X, (y.1:ℝ)⁻¹*(y.2:ℝ)⁻¹) = _
        dsimp only [Z]
        rw [Finset.sum_product, Finset.sum_mul_sum]
  calc
    _ ≤ (∑ e ∈ X, (e:ℝ)⁻¹)*(Z*Z*M) := by
      apply weighted_sum_bound
      intro e he
      calc
        _ ≤ (∑ y ∈ Y, (y.1:ℝ)⁻¹*(y.2:ℝ)⁻¹)*((e:ℝ)⁻¹*M) :=
          weighted_sum_bound _ _ _ (fun y hy => (hF e he y hy).trans_eq (by ring))
        _ ≤ (Z*Z)*((e:ℝ)⁻¹*M) :=
          mul_le_mul_of_nonneg_right hYw (by positivity)
        _ = _ := by ring
    _ = Z^3*M := by change Z*(Z*Z*M) = _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hZ hZle 3) hM

end AquilaRow

end

section

namespace AquilaFinal

open scoped Classical
noncomputable section

def coeff (N h U q v : ℕ) : ℝ :=
  ∑ d ∈ (q/v).divisors.filter (fun d =>
    U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
      (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
    (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)

def sifted (N a q J : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
    x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))

def weight (x : ℕ × ℕ) : ℝ :=
  (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2

def inner (N a q t D₀ J K R G B₀ B : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ x ∈ (sifted N a q J).filter (fun x => K < x.1*x.2),
    ∑ y ∈ (sifted N a t J).filter (fun y =>
      K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
      (x.1*x.2).gcd (y.1*y.2) ≤ G ∧ (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t),
      weight x * weight y * AquilaRowCRT.frozenKernel N a q t D₀ (x.1*x.2) (y.1*y.2) B₀ B I

def mobiusBound (K₀ : ℝ) : Prop :=
  ∀ X : ℕ, |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ K₀ * (X : ℝ)^(53/100 : ℝ)

def InnerBound : Prop :=
  ∀ K₀ : ℝ, 0 < K₀ → mobiusBound K₀ → ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (N a q t D₀ J K R G B₀ B : ℕ) (I : Finset ℕ) (D : ℝ),
      4 ≤ N → 1 ≤ a → 1 ≤ q → 1 ≤ t → 1 ≤ J → 1 ≤ K → 1 ≤ R → 1 ≤ G →
      1 ≤ B₀ → B₀ < B → B ≤ N → a*q ≤ N → a*t ≤ N →
      (∀ r ∈ I, a*q*r < N ∧ a*t*r < N) →
      1 ≤ D → (∀ n ≤ N^10, (n.divisors.card : ℝ) ≤ D) →
      |inner N a q t D₀ J K R G B₀ B I| ≤
        (C₀ * ((G : ℝ) * (B : ℝ) * (J : ℝ) ^ (-(47/100 : ℝ)) *
          (3 + Real.log (N : ℝ))^6 * D^4)) * (I.card : ℝ)

private def weightedInner (c d : ℝ) (N a q t D₀ J K R G B₀ B : ℕ) (I : Finset ℕ) : ℝ :=
  ∑ x ∈ (sifted N a q J).filter (fun x => K < x.1*x.2),
    ∑ y ∈ (sifted N a t J).filter (fun y =>
      K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
      (x.1*x.2).gcd (y.1*y.2) ≤ G ∧ (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t),
      c * d * weight x * weight y * AquilaRowCRT.frozenKernel N a q t D₀ (x.1*x.2) (y.1*y.2) B₀ B I

private theorem factor_weights (c d : ℝ) (N a q t D₀ J K R G B₀ B : ℕ) (I : Finset ℕ) :
    weightedInner c d N a q t D₀ J K R G B₀ B I = c*d*inner N a q t D₀ J K R G B₀ B I := by
  simp only [weightedInner, inner, Finset.mul_sum, mul_assoc]

private theorem q_range {N a R q : ℕ} (ha : 1 ≤ a) (hR : 1 ≤ R)
    (h : q ∈ Finset.Icc 1 ((N-1)/(a*R))) : 1 ≤ q ∧ a*q ≤ N ∧ q ≤ N := by
  obtain ⟨hq, hu⟩ := Finset.mem_Icc.mp h
  have hmul := (Nat.le_div_iff_mul_le (by positivity : 0 < a*R)).mp hu
  have haq : a*q ≤ N := calc
    a*q ≤ a*q*R := by simpa using Nat.mul_le_mul_left (a*q) hR
    _ = q*(a*R) := by ac_rfl
    _ ≤ N-1 := hmul
    _ ≤ _ := Nat.sub_le _ _
  exact ⟨hq, haq, (by simpa using Nat.mul_le_mul_right q ha : q ≤ a*q).trans haq⟩

theorem frozen_of_inner (hin : InnerBound) : (by
  classical
  exact
    let A := fun (N h U q v : ℕ) =>
      ∑ d ∈ (q/v).divisors.filter (fun d =>
          U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
            (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)
    let S := fun (N a q J : ℕ) =>
      ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
        x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))
    let w := fun x : ℕ × ℕ =>
      (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2
    let F := fun (N a q t D k l B₀ B : ℕ) (I : Finset ℕ) =>
      let s := k.lcm l
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ s.divisors.filter (fun m => B₀ < m ∧ m ≤ B),
          ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
            (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
              ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))) / (s : ℝ)
    (∃ K : ℝ, 0 < K ∧ ∀ X : ℕ,
      |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ K * (X : ℝ)^(53/100 : ℝ)) →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
      let K := ⌊(N : ℝ)^(1/250 : ℝ)⌋₊
      let G := ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(1/10 : ℝ)⌋₊
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ R → (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        let B₀ := ⌊min ((N : ℝ)^(1/5000 : ℝ))
          ((N : ℝ)^(3/50000 : ℝ) * (R : ℝ)^(2/5 : ℝ))⌋₊
        let B := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
        B₀ < B →
        let Q : Finset ℕ := (Finset.Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
          q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
        let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
        |∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)),
          ∑ v ∈ VQ q, ∑ z ∈ VQ t,
            let I := (Finset.Ico R (2*R)).filter (fun r : ℕ =>
              M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
            ∑ x ∈ (S N a q J).filter (fun x : ℕ × ℕ => K < x.1*x.2), ∑ y ∈ (S N a t J).filter (fun y : ℕ × ℕ =>
              K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
                (x.1*x.2).gcd (y.1*y.2) ≤ G ∧
                (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t),
                A N h U q v * A N h U t z * w x * w y *
                  F N a q t (h*N) (x.1*x.2) (y.1*y.2) B₀ B I| ≤ C * ((N : ℝ)^2 / (R : ℝ)) * (N : ℝ)^(-(1/40000 : ℝ))) := by
  classical
  dsimp only
  intro hμ
  obtain ⟨K₀, hK₀, hMertens⟩ := hμ
  obtain ⟨C₀, hC₀, hinner⟩ := hin K₀ hK₀ hMertens
  obtain ⟨C, hC, habsorb⟩ := AquilaAbsorb.absorb 6 8
  refine ⟨C₀*C, mul_pos hC₀ hC, 4, by decide, ?_⟩
  intro N hN _hev a h V W R ha _hh _hdv _hac _halog _hhlog _hvlog _hvw _hwlog hR _hRmax hBB
  let X := (N : ℝ)
  let U := ⌊X^(1/100 : ℝ)⌋₊
  let M := ⌊X^(11/20 : ℝ)⌋₊
  let J := ⌊X^(1/2000 : ℝ)⌋₊
  let K := ⌊X^(1/250 : ℝ)⌋₊
  let G := ⌊X^(1/10000 : ℝ)⌋₊
  let H := ⌊X^(1/10 : ℝ)⌋₊
  let B₀ := ⌊min (X^(1/5000 : ℝ)) (X^(3/50000 : ℝ) * (R:ℝ)^(2/5 : ℝ))⌋₊
  let B := ⌊X^(21/200000 : ℝ)⌋₊
  let Q : Finset ℕ := (Finset.Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ => q.Coprime N ∧ X^(49/100:ℝ) < q)
  let T := fun q : ℕ => Q.filter (fun t => Nat.gcd q t ≤ U ∧ (q+H < t ∨ t+H < q))
  let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
  let I := fun q t v z : ℕ => (Finset.Ico R (2*R)).filter (fun r =>
    M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
  let A := coeff N h U
  let F := fun q t v z : ℕ => inner N a q t (h*N) J K R G B₀ B (I q t v z)
  have hN1 : 1 ≤ N := by omega
  have hx : 1 ≤ X := by dsimp [X]; exact_mod_cast hN1
  have hx0 : 0 < X := by linarith
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have floor1 (y : ℝ) (hy : 1 ≤ y) : 1 ≤ ⌊y⌋₊ :=
    (Nat.le_floor_iff (by linarith)).mpr (by simpa using hy)
  have hB₀ : 1 ≤ B₀ := floor1 _ (le_min (Real.one_le_rpow hx (by norm_num))
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx (by norm_num)) (Real.one_le_rpow hr (by norm_num))))
  have hBN : B ≤ N := by
    have hBX : ((B : ℕ) : ℝ) ≤ X := (Nat.floor_le (by positivity : 0 ≤ X^(21/200000:ℝ))).trans
      ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (21/200000:ℝ) ≤ 1)).trans_eq (Real.rpow_one X))
    dsimp [X] at hBX
    exact_mod_cast hBX
  have hT q (_ : q ∈ Q) : T q ⊆ Q := Finset.filter_subset _ _
  have hQ (q : ℕ) (hq : q ∈ Q) : 1 ≤ q ∧ a*q ≤ N ∧ q ≤ N :=
    q_range ha hR (Finset.mem_filter.mp hq).1
  obtain ⟨D, hD, hτ, hab⟩ := habsorb N hN1
  let P : ℝ := (G:ℝ)*B*(J:ℝ)^(-(47/100 : ℝ))*(3+Real.log X)^6
  let Z := C₀ * (P*D^4)
  have hZ : 0 ≤ Z := by dsimp [Z, P]; positivity
  have hF (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q)
      (v : ℕ) (_ : v ∈ VQ q) (z : ℕ) (_ : z ∈ VQ t) :
      |F q t v z| ≤ Z * ((I q t v z).card : ℝ) := by
    have htQ := hT q hq ht
    apply hinner N a q t (h*N) J K R G B₀ B (I q t v z) D hN ha (hQ q hq).1 (hQ t htQ).1
      (floor1 _ (Real.one_le_rpow hx (by norm_num))) (floor1 _ (Real.one_le_rpow hx (by norm_num)))
      hR (floor1 _ (Real.one_le_rpow hx (by norm_num))) hB₀ hBB hBN
      (hQ q hq).2.1 (hQ t htQ).2.1 _ hD hτ
    intro r hrI
    obtain ⟨_, _, hrq, hrt⟩ := (Finset.mem_filter.mp hrI).2
    simpa only [Nat.mul_right_comm a q r, Nat.mul_right_comm a t r] using And.intro hrq hrt
  have hNpow : N ≤ N^10 := le_self_pow₀ hN1 (by decide)
  have ho := AquilaOuter.outer_budget N R (by omega) Q T VQ I A F D Z (by linarith) hZ
    (AquilaOuter.q_card_mul N a R ha Q (Finset.filter_subset _ _))
    (fun q hq => (hQ q hq).2.2) hT
    (fun _ _ => Finset.filter_subset _ _)
    (fun n hn => hτ n (hn.trans hNpow))
    (fun q _ v _ => AquilaOuter.weight_le_divisor_count (q/v) _ (Finset.filter_subset _ _))
    (fun _ _ _ _ _ _ _ _ => Finset.filter_subset _ _) hF
  change |∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ VQ q, ∑ z ∈ VQ t,
    weightedInner (A q v) (A t z) N a q t (h*N) J K R G B₀ B (I q t v z)| ≤ _
  simp_rw [factor_weights]
  change P * D^8 ≤ C * X^(-(1/40000:ℝ)) at hab
  apply ho.trans
  calc
    X^2/(R:ℝ)*D^4*Z = (C₀*(X^2/(R:ℝ))) * (P*D^8) := by dsimp [Z]; ring
    _ ≤ (C₀*(X^2/(R:ℝ))) * (C*X^(-(1/40000:ℝ))) :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    _ = _ := by dsimp [X]; ring

end
end AquilaFinal

end

section

namespace AquilaRow

open scoped Classical
open AquilaFinal

theorem double_rewrite (N a q t D₀ J K R G B₀ B : ℕ) (I : Finset ℕ) :
    inner N a q t D₀ J K R G B₀ B I =
    ∑ e ∈ Finset.Ioc J N,
      ∑ y ∈ (sifted N a t J).filter (fun y => K < y.1*y.2),
        (ArithmeticFunction.vonMangoldt e * weight y) *
        ∑ n ∈ (Finset.Ioc J N).filter
          (sectionBase N (a*q*N) K R G (max q t-min q t) e (y.1*y.2)),
          (ArithmeticFunction.moebius n : ℝ) *
            AquilaRowCRT.frozenKernel N a q t D₀ (n*e) (y.1*y.2) B₀ B I := by
  classical
  let X := Finset.Ioc J N
  let Y := (sifted N a t J).filter (fun y => K < y.1*y.2)
  let P := fun (n e : ℕ) => n*e ≤ N ∧ (n*e).Coprime (a*q*N) ∧ K < n*e
  let Q := fun (n e : ℕ) (y : ℕ × ℕ) => R ≤ G*(n*e).lcm (y.1*y.2) ∧
    (n*e).gcd (y.1*y.2) ≤ G ∧ (n*e).gcd (y.1*y.2) ∣ max q t-min q t
  have heqx : Finset.Icc (J+1) N = X := by ext n; simp [X]
  have hS : (sifted N a q J).filter (fun x => K < x.1*x.2) =
      (X ×ˢ X).filter (fun x => P x.1 x.2) := by
    ext x
    simp only [sifted, heqx, Finset.mem_filter, Finset.mem_product, P]
    tauto
  unfold AquilaFinal.inner
  rw [hS]
  have h := swap_double X Y P Q
    (fun n e y => AquilaRowCRT.frozenKernel N a q t D₀ (n*e) (y.1*y.2) B₀ B I)
    (fun n => (ArithmeticFunction.moebius n : ℝ))
    (fun e y => ArithmeticFunction.vonMangoldt e * weight y)
  refine Eq.trans ?_ (Eq.trans h ?_)
  · refine Finset.sum_congr ?_ ?_
    · ext x
      simp only [Finset.mem_filter]
      rfl
    intro x _
    refine Finset.sum_congr ?_ ?_
    · ext y
      simp only [Y, Q, Finset.mem_filter, and_assoc]
    intro y _
    simp only [weight]
    ring
  · apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [X, Finset.mem_filter, P, Q, sectionBase]
    tauto

end AquilaRow

end

section

namespace AquilaRow

open scoped Classical
open AquilaFinal

theorem complete_inner : InnerBound := by
  classical
  intro Kμ hKμ hprefix
  refine ⟨2*Kμ, by positivity, ?_⟩
  intro N a q t D₀ J K R G B₀ B I D hN ha hq ht hJ hK hR hG hB₀ hgap hBN haq hat hrI hD hτ
  let X := Finset.Ioc J N
  let Y := (sifted N a t J).filter (fun y => K < y.1*y.2)
  let L := 3+ Real.log (N:ℝ)
  let U := 2*Kμ*D^3*(G:ℝ)*(J:ℝ)^(-(47/100:ℝ))*L
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hD0 : 0 ≤ D := by linarith
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hX : X ⊆ Finset.Icc 1 N := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega,
      (Finset.mem_Ioc.mp hn).2⟩
  have hyX : Y ⊆ X.product X := by
    intro y hy
    obtain ⟨hs,_⟩ := Finset.mem_filter.mp hy
    obtain ⟨hp,_⟩ := Finset.mem_filter.mp hs
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
    simp only [Finset.mem_Icc] at h1 h2
    exact Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,h1.2⟩,
      Finset.mem_Ioc.mpr ⟨by omega,h2.2⟩⟩
  have hH : 0 < a*q*N := by positivity
  have hHn : a*q*N ≤ N^2 := by simpa [pow_two] using Nat.mul_le_mul_right N haq
  let M := L^2*((I.card:ℝ)*((B:ℝ)*D*U))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hΛ (n : ℕ) (hn : n ∈ X) : |ArithmeticFunction.vonMangoldt n| ≤ L := by
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hI := Finset.mem_Icc.mp (hX hn)
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
        (show (n:ℝ) ≤ (N:ℝ) by exact_mod_cast hI.2)).trans
      (by dsimp [L]; linarith))
  rw [double_rewrite]
  apply (triple_harmonic_budget X Y hX hyX _ M hM ?_).trans
  · have hl : 1+Real.log (N:ℝ) ≤ L := by dsimp [L]; linarith
    calc
      _ ≤ L^3*M := by gcongr
      _ = _ := by dsimp [M,U,L]; ring
  intro e he y hy
  let l := y.1*y.2
  have hE := Finset.mem_Icc.mp (hX he)
  obtain ⟨hy₁,hy₂⟩ := Finset.mem_product.mp (hyX hy)
  have hy1 := Finset.mem_Icc.mp (hX hy₁)
  have hy2 := Finset.mem_Icc.mp (hX hy₂)
  have hl : 0 < l := Nat.mul_pos (by omega) (by omega)
  have hs : l ≤ N ∧ l.Coprime (a*t*N) := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
  have hc : l.Coprime (a*t) := hs.2.coprime_dvd_right (dvd_mul_right _ _)
  have hwt : |ArithmeticFunction.vonMangoldt e * weight y| ≤ L^2 := by
    rw [weight, abs_mul, abs_mul, pow_two]
    have hm : |(ArithmeticFunction.moebius y.1 : ℝ)| ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := y.1))
    exact mul_le_mul (hΛ e he) ((mul_le_mul hm (hΛ y.2 hy₂) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)) (by positivity) hL
  have hsection : |∑ n ∈ X.filter (sectionBase N (a*q*N) K R G (max q t-min q t) e l),
      (ArithmeticFunction.moebius n : ℝ)*AquilaRowCRT.frozenKernel N a q t D₀ (n*e) l B₀ B I|
      ≤ (I.card:ℝ)*((B:ℝ)*D*(U/((e:ℝ)*(l:ℝ)))) := by
    rw [show X = Finset.Ioc J N from rfl, section_rewrite (by omega : 0 < e) hl
      (dvd_mul_right _ _) hc hB₀ hrI]
    have hP (r : ℕ) (hr : r ∈ I.filter (fun r => r.Coprime D₀)) :
        (N-a*q*r)*(N-a*t*r) ≠ 0 ∧ ((((N-a*q*r)*(N-a*t*r)).divisors.card : ℕ) : ℝ) ≤ D := by
      obtain ⟨h1,h2⟩ := hrI r (Finset.mem_filter.mp hr).1
      refine ⟨Nat.mul_ne_zero (by omega) (by omega), hτ _ ?_⟩
      calc
        _ ≤ N*N := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
        _ ≤ N^10 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)
    apply (section_budget (fun r => (N-a*q*r)*(N-a*t*r)) _ (by omega : 0 < e) hl hU hP ?_).trans
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_filter_le I _
    intro r hr m hm d hd
    obtain ⟨hlom,hhim⟩ := Finset.mem_Ioc.mp hm
    exact sectionTail hKμ hprefix hN hH hHn hJ (by omega) (hhim.trans hBN)
      (by omega) hl hs.1 hG hR (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
      (fun n _ hn => hτ n hn)
  rw [abs_mul]
  apply (mul_le_mul hwt hsection (abs_nonneg _) (sq_nonneg _)).trans_eq
  dsimp only [M, l]
  push_cast
  ring

end AquilaRow

end

theorem Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanShortRowGap : (by
  classical
  exact
    let A := fun (N h U q v : ℕ) =>
      ∑ d ∈ (q/v).divisors.filter (fun d =>
          U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
            (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)
    let S := fun (N a q J : ℕ) =>
      ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
        x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))
    let w := fun x : ℕ × ℕ =>
      (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2
    let F := fun (N a q t D k l B₀ B : ℕ) (I : Finset ℕ) =>
      let s := k.lcm l
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ s.divisors.filter (fun m => B₀ < m ∧ m ≤ B),
          ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
            (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
              ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))) / (s : ℝ)
    (∃ K : ℝ, 0 < K ∧ ∀ X : ℕ,
      |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ K * (X : ℝ)^(53/100 : ℝ)) →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
      let K := ⌊(N : ℝ)^(1/250 : ℝ)⌋₊
      let G := ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(1/10 : ℝ)⌋₊
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ R → (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        let B₀ := ⌊min ((N : ℝ)^(1/5000 : ℝ))
          ((N : ℝ)^(3/50000 : ℝ) * (R : ℝ)^(2/5 : ℝ))⌋₊
        let B := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
        B₀ < B →
        let Q : Finset ℕ := (Finset.Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
          q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
        let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
        |∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)),
          ∑ v ∈ VQ q, ∑ z ∈ VQ t,
            let I := (Finset.Ico R (2*R)).filter (fun r : ℕ =>
              M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
            ∑ x ∈ (S N a q J).filter (fun x : ℕ × ℕ => K < x.1*x.2), ∑ y ∈ (S N a t J).filter (fun y : ℕ × ℕ =>
              K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
                (x.1*x.2).gcd (y.1*y.2) ≤ G ∧
                (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t),
                A N h U q v * A N h U t z * w x * w y *
                  F N a q t (h*N) (x.1*x.2) (y.1*y.2) B₀ B I| ≤ C * ((N : ℝ)^2 / (R : ℝ)) * (N : ℝ)^(-(1/40000 : ℝ))) := by
  exact AquilaFinal.frozen_of_inner AquilaRow.complete_inner
