import Mathlib
import Main
import Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits

-- The real-cutoff reduction follows lXiaoSel1's triple-density note.
-- The two-point law used at the end is the accepted residue theorem.
-- Developed with OpenAI Codex.
noncomputable section
namespace RealRowDefect
open Finset Filter
open scoped Classical Topology

def s : ℝ := 1 - Real.log 2
def S (X : ℝ) (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → ((p^2:ℕ):ℝ) ≤ X
def v (X : ℝ) (n : ℕ) : ℝ := if 0 < n ∧ S X n then 1 else 0
def I (X : ℝ) := Icc 2 (⌊X⌋₊-1)
def ps (X : ℝ) := (Icc 2 (⌊X⌋₊-1)).filter fun p : ℕ => p.Prime ∧ X < ((p^2:ℕ):ℝ)
def B (X : ℝ) (n : ℕ) := (v X (n-1)-s)*(v X (n+1)-s)
def R (X : ℝ) := (∑ p ∈ ps X, ∑ q ∈ Icc 1 ((⌊X⌋₊-1)/p), B X (p*q)) / X
def Q (X : ℝ) := (((I X).filter (fun m => S X (m-1) ∧ S X m ∧ S X (m+1))).card:ℝ)/X
def avg (X : ℝ) (f : ℕ → ℝ) := (∑ m ∈ I X, f m)/X

lemma trim (f : ℝ → ℕ → ℝ) (hf : ∀ X n, |f X n| ≤ 1)
    {a : ℝ} (ha : Tendsto (fun X : ℝ => (∑ n ∈ Icc 1 ⌊X⌋₊, f X n)/X) atTop (𝓝 a))
    (r : ℕ) (hr : r ≤ 2) :
    Tendsto (fun X => avg X (fun m => f X (m-1+r))) atTop (𝓝 a) := by
  have e : ∀ᶠ X : ℝ in atTop, |(∑ n ∈ Icc 1 ⌊X⌋₊, f X n)/X - avg X (fun m => f X (m-1+r))| ≤ 2/X := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    let g := fun m : ℕ => m-1+r
    have hi : Set.InjOn g ↑(I X) := by
      intro m hm n hn he
      have := mem_Icc.mp (show m ∈ I X from hm)
      have := mem_Icc.mp (show n ∈ I X from hn)
      unfold g at he
      omega
    have hs : (I X).image g ⊆ Icc 1 ⌊X⌋₊ := by
      intro i h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      have := mem_Icc.mp hm
      unfold g
      apply mem_Icc.mpr
      omega
    rw [avg,← sub_div,abs_div,abs_of_pos hX]
    apply div_le_div_of_nonneg_right _ hX.le
    rw [← sum_image (f := f X) hi,← sum_sdiff_eq_sub hs]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 (fun i _ => hf X i)).trans ?_)
    rw [nsmul_eq_mul,mul_one,card_sdiff_of_subset hs,card_image_iff.mpr hi,I,
      Nat.card_Icc,Nat.card_Icc]
    exact_mod_cast (show ⌊X⌋₊+1-1-(⌊X⌋₊-1+1-2) ≤ 2 by omega)
  have hz : Tendsto (fun X : ℝ => 2/X) atTop (𝓝 0) := tendsto_id.const_div_atTop 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun X => (∑ n ∈ Icc 1 ⌊X⌋₊, f X n)/X - 2/X) atTop (𝓝 a) by
      simpa using ha.sub hz)
    (show Tendsto (fun X => (∑ n ∈ Icc 1 ⌊X⌋₊, f X n)/X + 2/X) atTop (𝓝 a) by
      simpa using ha.add hz)
  · filter_upwards [e] with X hx
    linarith only [(abs_le.mp hx).2]
  · filter_upwards [e] with X hx
    linarith only [(abs_le.mp hx).1]

def PairLaw : Prop := (by
  classical
  exact let s : ℝ := 1 - Real.log 2
    let S := fun (X : ℝ) (n : ℕ) =>
      ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
    let x : ℝ → ℕ → ℤ := fun X n => if 0 < n ∧ S X n then 1 else 0
    ∀ r h : ℕ, r < 12 →
      Filter.Tendsto (fun X : ℝ =>
        ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          if n % 12 = r then x X n * x X (n + h) else 0 : ℤ) : ℝ) / X)
        Filter.atTop (nhds ((if h = 0 then s else s^2) / 12)))

lemma unmasked (law : PairLaw) (h : ℕ) :
    Tendsto (fun X : ℝ => (∑ n ∈ Icc 1 ⌊X⌋₊, v X n * v X (n+h))/X)
      atTop (𝓝 (if h = 0 then s else s^2)) := by
  let W := fun (r : ℕ) (X : ℝ) => (∑ n ∈ Icc 1 ⌊X⌋₊,
    if n % 12 = r then v X n * v X (n+h) else 0)/X
  let c := if h = 0 then s else s^2
  have hw : ∀ r ∈ range 12, Tendsto (W r) atTop (𝓝 (c/12)) := by
    intro r hr
    apply (law r h (mem_range.mp hr)).congr'
    filter_upwards with X
    unfold W v S
    push_cast
    rfl
  have hlim := tendsto_finsetSum (range 12) hw
  rw [sum_const,card_range,nsmul_eq_mul,show ((12:ℕ):ℝ)*(c/12) = c by norm_num;ring] at hlim
  apply hlim.congr'
  filter_upwards with X
  unfold W
  rw [← sum_div,sum_comm]
  refine congrArg (fun z : ℝ => z/X) (sum_congr rfl fun n _ => ?_)
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.mod_lt n (by decide : 0 < 12)))]

def A (j : ℕ) (X : ℝ) (m : ℕ) := v X (m-1+j)
def single (j : ℕ) (X : ℝ) := avg X (A j X)
def pairs (j h : ℕ) (X : ℝ) := avg X (fun m => A j X m * A (j+h) X m)

lemma pair_lim (law : PairLaw) (j h : ℕ) (hj : j ≤ 2) :
    Tendsto (pairs j h) atTop (𝓝 (if h = 0 then s else s^2)) := by
  have he : ∀ X n, |v X n * v X (n+h)| ≤ 1 := by
    intro X n
    unfold v
    split_ifs <;> norm_num
  unfold pairs A
  simpa only [add_assoc] using trim (fun X n => v X n * v X (n+h)) he (unmasked law h) j hj

lemma single_lim (law : PairLaw) (j : ℕ) (hj : j ≤ 2) :
    Tendsto (single j) atTop (𝓝 s) := by
  have h := pair_lim law j 0 hj
  rw [ite_eq_left rfl] at h
  apply h.congr'
  filter_upwards with X
  simp only [pairs,single,A,avg,add_zero,v]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  split <;> simp

lemma ones :
    Tendsto (fun X => avg X (fun _ => 1)) atTop (𝓝 1) := by
  have t : Tendsto (fun X : ℝ => 2/X) atTop (𝓝 0) := tendsto_id.const_div_atTop 2
  have hh : Tendsto (fun X : ℝ => (⌊X⌋₊ : ℝ)/X - 2/X) atTop (𝓝 1) := by
    simpa using (tendsto_nat_floor_div_atTop (R := ℝ)).sub t
  apply hh.congr'
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually_ge_atTop 2] with X hx
  rw [avg,I,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,← sub_div,
    show ⌊X⌋₊-1+1-2=⌊X⌋₊-2 by omega,Nat.cast_sub hx]
  norm_num

-- The large prime is unique since two such factors have product greater
-- than X. This is the real-cutoff version of the centered identity.
lemma pivot (X : ℝ) (m : ℕ) (hm : m ∈ I X) :
    (∑ p ∈ ps X, if p ∣ m then (1:ℝ) else 0) = 1 - v X m := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  have hpos : 0 < m := by omega
  unfold v
  by_cases h : S X m
  · rw [ite_eq_left ⟨hpos,h⟩,sub_self]
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨_,hpr,hb⟩ := mem_filter.mp hp
    exact ite_eq_right fun hd => hb.not_ge (h p hpr hd)
  rw [ite_eq_right (fun hh => h hh.2),sub_zero]
  unfold S at h
  push Not at h
  obtain ⟨p,hp,hd,hb⟩ := h
  have hp' : p ∈ ps X := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_dvd hpos hd).trans hu⟩,hp,hb⟩
  rw [sum_eq_single_of_mem p hp',ite_eq_left hd]
  intro q hq hne
  refine ite_eq_right fun hd' => ?_
  obtain ⟨_,hq,hb'⟩ := mem_filter.mp hq
  have hle : p*q ≤ ⌊X⌋₊ :=
    (Nat.le_of_dvd hpos (((Nat.coprime_primes hp hq).mpr hne.symm).mul_dvd_of_dvd_of_dvd hd hd')).trans
      (hu.trans (Nat.sub_le _ _))
  rcases le_total p q with hv|hv
  · apply hb.not_ge
    have hx : 1 ≤ X := Nat.floor_pos.mp (by omega)
    apply (Nat.le_floor_iff (by linarith : 0 ≤ X)).mp
    rw [pow_two]
    exact (Nat.mul_le_mul_left p hv).trans hle
  · apply hb'.not_ge
    have hx : 1 ≤ X := Nat.floor_pos.mp (by omega)
    apply (Nat.le_floor_iff (by linarith : 0 ≤ X)).mp
    rw [pow_two]
    exact (Nat.mul_le_mul_right q hv).trans hle

lemma reindex (X : ℝ) {p : ℕ} (hp : p ∈ ps X) :
    (∑ q ∈ Icc 1 ((⌊X⌋₊-1)/p), B X (p*q)) =
      ∑ n ∈ I X, (if p ∣ n then (1:ℝ) else 0) * B X n := by
  have hp' := (mem_filter.mp hp).2.1
  have hp0 := hp'.pos
  simp only [ite_mul,one_mul,zero_mul,← sum_filter]
  refine sum_bij (fun q _ => p*q) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    obtain ⟨hl,hu⟩ := mem_Icc.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.two_le.trans (Nat.le_mul_of_pos_right p hl),
      by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hp0).mp hu⟩,dvd_mul_right _ _⟩
  · intro i _ j _ he
    exact Nat.mul_left_cancel hp0 he
  · intro n hn
    obtain ⟨hn,q,rfl⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact ⟨q,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (by omega : 0 < p*q),
      (Nat.le_div_iff_mul_le hp0).mpr (by rwa [mul_comm])⟩,rfl⟩

lemma row_identity (X : ℝ) :
    R X = avg X (fun n => (1-v X n)*B X n) := by
  unfold R avg
  congr 1
  trans ∑ p ∈ ps X, ∑ n ∈ I X, (if p ∣ n then (1:ℝ) else 0) * B X n
  · exact sum_congr rfl fun _ hp => reindex X hp
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_mul,pivot X n hn]

lemma combined (X : ℝ) :
    Q X = pairs 0 2 X - s*(single 0 X + single 2 X) +
      s*(pairs 0 1 X + pairs 1 1 X) + s^2*(avg X (fun _ => 1) - single 1 X) - R X := by
  have he : Q X = avg X (fun m =>
      A 0 X m * A 2 X m - s*(A 0 X m + A 2 X m) +
      s*(A 0 X m * A 1 X m + A 1 X m * A 2 X m) +
      s^2*(1-A 1 X m) - (1-v X m)*B X m) := by
    rw [Q,← sum_boole,avg]
    refine congrArg (fun t : ℝ => t/X) (sum_congr rfl fun m hm => ?_)
    have hp := (mem_Icc.mp hm).1
    have htr : (if S X (m-1) ∧ S X m ∧ S X (m+1) then (1:ℝ) else 0) =
        v X (m-1) * v X m * v X (m+1) := by
      simp only [v,show 0 < m-1 by omega,show 0 < m by omega,show 0 < m+1 by omega,true_and]
      by_cases hm : S X (m-1) <;> by_cases hn : S X m <;> by_cases hl : S X (m+1) <;>
        simp [hm,hn,hl]
    rw [htr]
    simp only [A,B,add_zero,show m-1+1=m by omega,show m-1+2=m+1 by omega]
    ring
  rw [he,row_identity]
  simp only [single,pairs,avg,zero_add,show (1:ℕ)+1=2 by rfl,
    sum_add_distrib,sum_sub_distrib,← mul_sum]
  ring

lemma result (law : PairLaw) (hr : Tendsto R atTop (𝓝 0)) : Tendsto Q atTop (𝓝 (s^3)) := by
  have h02 : Tendsto (pairs 0 2) atTop (𝓝 (s^2)) := by simpa using pair_lim law 0 2 (by decide)
  have h01 : Tendsto (pairs 0 1) atTop (𝓝 (s^2)) := by simpa using pair_lim law 0 1 (by decide)
  have h12 : Tendsto (pairs 1 1) atTop (𝓝 (s^2)) := by simpa using pair_lim law 1 1 (by decide)
  have h := (((h02.sub (((single_lim law 0 (by decide)).add (single_lim law 2 (by decide))).const_mul s)).add
    ((h01.add h12).const_mul s)).add ((ones.sub (single_lim law 1 (by decide))).const_mul (s^2))).sub hr
  rw [show s^2 - s*(s+s) + s*(s^2+s^2) + s^2*(1-s) - 0 = s^3 by ring] at h
  exact h.congr' (Eventually.of_forall fun X => (combined X).symm)

end RealRowDefect
end

theorem Conjectures.Erdos.SmoothTriplesRealRowsToTripleLimit : (by
  classical
  exact
    let s : ℝ := 1 - Real.log 2
    let B := fun (X : ℝ) (n : ℕ) =>
      let S := fun m : ℕ =>
        if 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → ((p ^ 2 : ℕ) : ℝ) ≤ X then (1 : ℝ) else 0
      (S (n - 1) - s) * (S (n + 1) - s)
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    let P := fun X : ℝ => (Finset.Icc 2 (N X)).filter
      (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
    let D := fun X : ℝ =>
      (∑ p ∈ P X, ∑ q ∈ Finset.Icc 1 (N X / p), B X (p*q)) / X
    Filter.Tendsto D Filter.atTop (nhds 0) →
      let S := fun (X : ℝ) (n : ℕ) =>
        ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
      let Q := fun X : ℝ =>
        (((Finset.Icc 2 (⌊X⌋₊ - 1)).filter fun m : ℕ =>
          S X (m-1) ∧ S X m ∧ S X (m+1)).card : ℝ) / X
      let a := ((1 : ℝ) - Real.log 2)^3
      Filter.Tendsto Q Filter.atTop (nhds a)) := by
  intro s B N P D hr
  exact RealRowDefect.result Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits hr
