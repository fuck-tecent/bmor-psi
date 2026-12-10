import Conjectures.Goldbach.KcTargetThm113Powers.TypeIRows
import Conjectures.Goldbach.KcTargetThm113Powers.TypeIMain

namespace GoldbachPreparation.TypeIWeights
open Finset Filter TypeIRows TypeIBrun TypeIMain ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

lemma monotone_variation {u v : ℕ → ℝ} {D E : ℝ} (X : ℕ)
    (inc : Monotone u) (dec : Antitone v)
    (hu : ∀ q, 0 ≤ u q ∧ u q ≤ D) (hv : ∀ q, 0 ≤ v q ∧ v q ≤ E) :
    variation (fun q => u q*v q) X ≤ 4*(D*E) := by
  have dp := (hu 0).1.trans (hu 0).2
  have ep := (hv 0).1.trans (hv 0).2
  have prod (q : ℕ) := mul_le_mul (hu q).2 (hv q).2 (hv q).1 dp
  have d (i : ℕ) : |u (i+1)*v (i+1)-u (i+2)*v (i+2)| ≤
      E*(u (i+2)-u (i+1))+D*(v (i+1)-v (i+2)) := by
    have h : i+1 ≤ i+2 := by omega
    have ui := sub_nonneg.mpr (inc h)
    have vi := sub_nonneg.mpr (dec h)
    rw [show u (i+1)*v (i+1)-u (i+2)*v (i+2) =
         u (i+1)*(v (i+1)-v (i+2)) - v (i+2)*(u (i+2)-u (i+1)) by ring]
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (mul_nonneg (hu _).1 vi),abs_of_nonneg (mul_nonneg (hv _).1 ui)]
    linarith [mul_le_mul_of_nonneg_right (hu (i+1)).2 vi,
              mul_le_mul_of_nonneg_right (hv (i+2)).2 ui]
  have total := Finset.sum_le_sum (fun i (_ : i ∈ range X) => d i)
  have telescope₁ := Finset.sum_range_sub (fun j => u (j+1)) X
  have telescope₂ := Finset.sum_range_sub' (fun j => v (j+1)) X
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,telescope₁,telescope₂] at total
  unfold variation
  simp only [abs_of_nonneg (mul_nonneg (hu _).1 (hv _).1)]
  have lu := mul_le_mul_of_nonneg_left ((sub_le_self _ (hu 1).1).trans (hu (X+1)).2) ep
  have lv := mul_le_mul_of_nonneg_left ((sub_le_self _ (hv (X+1)).1).trans (hv 1).2) dp
  linarith [prod (X+1),prod 1,mul_comm D E]

lemma scale_variation (c : ℝ) (w : ℕ → ℝ) (X : ℕ) :
    variation (fun q => c*w q) X = |c| * variation w X := by
  unfold variation
  simp_rw [← mul_sub,abs_mul]
  rw [← Finset.mul_sum]
  ring

def logCap (N q : ℕ) : ℝ := Real.log ((max 1 (min N q) : ℕ) : ℝ)
def left (N lo q : ℕ) : ℝ := if lo < q then logCap N q else 0
def right (N a hi h q : ℕ) : ℝ :=
  if q ≤ hi then max 0 (logCap N (N-a*q) - logCap N h) else 0
def upTo (hi q : ℕ) : ℝ := if q ≤ hi then 1 else 0

def first (N a lo hi h q : ℕ) : ℝ := (μ h : ℝ)*(left N lo q * right N a hi h q)
def second (N lo hi : ℕ) (β : ℕ → ℝ) (h q : ℕ) : ℝ := β h*(left N lo q * upTo hi q)

lemma cap_mono (N : ℕ) : Monotone (logCap N) := by
  intro j k h
  apply Real.log_le_log (by exact_mod_cast (show 0 < max 1 (min N j) by omega))
  exact_mod_cast max_le_max_left 1 (min_le_min_left N h)
lemma cap_bounds {N : ℕ} (hN : 1 ≤ N) (q : ℕ) : 0 ≤ logCap N q ∧ logCap N q ≤ Real.log N := by
  refine ⟨Real.log_nonneg (by exact_mod_cast (le_max_left 1 (min N q))),?_⟩
  apply Real.log_le_log (by exact_mod_cast (show 0 < max 1 (min N q) by omega))
  exact_mod_cast max_le hN (min_le_left N q)
lemma cap_eq {N q : ℕ} (hq : 1 ≤ q) (hle : q ≤ N) : logCap N q = Real.log q := by
  simp [logCap,min_eq_right hle,max_eq_right hq]
lemma left_mono {N : ℕ} (hN : 1 ≤ N) (lo : ℕ) : Monotone (left N lo) := by
  intro j k h
  by_cases hm : lo < j
  · simpa [left,hm,hm.trans_le h] using cap_mono N h
  · by_cases hk : lo < k
    · simpa [left,hm,hk] using (cap_bounds hN k).1
    · simp [left,hm,hk]
lemma left_bounds {N : ℕ} (hN : 1 ≤ N) (lo q : ℕ) :
    0 ≤ left N lo q ∧ left N lo q ≤ Real.log N := by
  by_cases hp : lo < q
  · simpa [left,hp] using cap_bounds hN q
  · simpa [left,hp] using (cap_bounds hN q).1.trans (cap_bounds hN q).2
lemma right_anti (N a hi h : ℕ) : Antitone (right N a hi h) := by
  intro j k hj
  by_cases hk : k ≤ hi
  · simp only [right,hk,hj.trans hk,ite_true]
    apply max_le_max_left
    exact sub_le_sub_right (cap_mono N (Nat.sub_le_sub_left (Nat.mul_le_mul_left a hj) N)) _
  · by_cases hi' : j ≤ hi <;> simp [right,hk,hi']
lemma right_bounds {N : ℕ} (hN : 1 ≤ N) (a hi h q : ℕ) :
    0 ≤ right N a hi h q ∧ right N a hi h q ≤ Real.log N := by
  have lp := (cap_bounds hN q).1.trans (cap_bounds hN q).2
  by_cases hq : q ≤ hi
  · simp only [right,hq,ite_true]
    exact ⟨le_max_left ..,max_le lp ((sub_le_self _ (cap_bounds hN h).1).trans (cap_bounds hN _).2)⟩
  · simp [right,hq,lp]
lemma upTo_anti (hi : ℕ) : Antitone (upTo hi) := by
  intro j k hj
  by_cases hk : k ≤ hi
  · simp [upTo,hk,hj.trans hk]
  · by_cases hh : j ≤ hi <;> simp [upTo,hk,hh]
lemma upTo_bounds (hi q : ℕ) : 0 ≤ upTo hi q ∧ upTo hi q ≤ 1 := by
  by_cases hp : q ≤ hi <;> simp [upTo,hp]

theorem first_bounds {N : ℕ} (hN : 1 ≤ N) (a lo hi h X : ℕ) :
    variation (first N a lo hi h) X ≤ 8*(Real.log N)^2 ∧
    ∀ q, |first N a lo hi h q| ≤ (Real.log N)^2 := by
  have mu : |(μ h:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=h)
  have lp := (cap_bounds hN 1).1.trans (cap_bounds hN 1).2
  have v := monotone_variation X (left_mono hN lo) (right_anti N a hi h)
                (left_bounds hN lo) (right_bounds hN a hi h)
  constructor
  · unfold first; rw [scale_variation]
    have HH := mul_le_mul mu v (by unfold variation; positivity) (by norm_num)
    nlinarith [HH,sq_nonneg (Real.log N)]
  · intro q; unfold first; rw [abs_mul,abs_of_nonneg (mul_nonneg (left_bounds hN lo q).1 (right_bounds hN a hi h q).1)]
    have H := mul_le_mul (left_bounds hN lo q).2 (right_bounds hN a hi h q).2
                (right_bounds hN a hi h q).1 lp
    exact (mul_le_mul mu H (mul_nonneg (left_bounds hN lo q).1 (right_bounds hN a hi h q).1) (by norm_num)).trans_eq (by ring)

theorem second_bounds {N : ℕ} (hN : 1 ≤ N) (lo hi : ℕ) (β : ℕ → ℝ) (h X : ℕ)
    (hc : |β h| ≤ Real.log N) :
    variation (second N lo hi β h) X ≤ 8*(Real.log N)^2 ∧
    ∀ q, |second N lo hi β h q| ≤ (Real.log N)^2 := by
  have lp := (cap_bounds hN 1).1.trans (cap_bounds hN 1).2
  have v := monotone_variation X (left_mono hN lo) (upTo_anti hi)
                (left_bounds hN lo) (upTo_bounds hi)
  constructor
  · unfold second; rw [scale_variation]
    have HH := mul_le_mul hc v (by unfold variation; positivity) lp
    nlinarith [HH,sq_nonneg (Real.log N)]
  · intro q; unfold second; rw [abs_mul,abs_of_nonneg (mul_nonneg (left_bounds hN lo q).1 (upTo_bounds hi q).1)]
    have H := mul_le_mul (left_bounds hN lo q).2 (upTo_bounds hi q).2 (upTo_bounds hi q).1 lp
    exact (mul_le_mul hc H (mul_nonneg (left_bounds hN lo q).1 (upTo_bounds hi q).1) lp).trans_eq (by ring)

def pairSet (N Z U V : ℕ) : Finset (ℕ × ℕ) :=
  ((domain N Z U) ×ˢ (domain N Z V)).filter (fun t => t.1.Coprime t.2)
def product (t : ℕ × ℕ) := t.1*t.2
def support (N Z U V : ℕ) := (pairSet N Z U V).image product
def beta (N Z U V h : ℕ) : ℝ :=
  ∑ t ∈ (pairSet N Z U V).filter (fun t => product t = h), (μ t.1:ℝ)*vonMangoldt t.2

lemma pair_facts {N Z U V : ℕ} {t : ℕ × ℕ} (ht : t ∈ pairSet N Z U V) :
    t.1 ∈ domain N Z U ∧ t.2 ∈ domain N Z V ∧ t.1.Coprime t.2 := by
  obtain ⟨hp,hc⟩ := Finset.mem_filter.mp ht
  exact ⟨(Finset.mem_product.mp hp).1,(Finset.mem_product.mp hp).2,hc⟩

lemma beta_bound (N Z U V h : ℕ) (hp : 0 < h) :
    |beta N Z U V h| ≤ Real.log h := by
  let S := (pairSet N Z U V).filter (fun t => product t = h)
  have facts {t : ℕ × ℕ} (ht : t ∈ S) : 0 < t.2 ∧ t.1*t.2=h := by
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp ht
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (pair_facts hs).2.1).1).1,he⟩
  have inj : Set.InjOn (fun t : ℕ × ℕ => t.2) (↑S : Set (ℕ × ℕ)) := by
    intro x hx y hy e
    have h₁ := (facts hx).2.trans (facts hy).2.symm
    rw [show x.2=y.2 from e] at h₁
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (facts hy).1 h₁) e
  have sub : S.image Prod.snd ⊆ h.divisors := by
    intro m hm; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hm
    exact Nat.mem_divisors.mpr ⟨(facts ht).2 ▸ dvd_mul_left t.2 t.1,hp.ne'⟩
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ t ∈ S, vonMangoldt t.2 := by
          apply Finset.sum_le_sum
          intro t ht
          have hh : |(μ t.1:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=t.1)
          rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
          simpa using mul_le_mul_of_nonneg_right hh (vonMangoldt_nonneg (n:=t.2))
       _ = ∑ m ∈ S.image Prod.snd, vonMangoldt m := by rw [Finset.sum_image inj]
       _ ≤ ∑ m ∈ h.divisors, vonMangoldt m := Finset.sum_le_sum_of_subset_of_nonneg sub
                  (fun _ _ _ => vonMangoldt_nonneg)
       _ = _ := vonMangoldt_sum

/-- Undo the grouping with an arbitrary row-dependent test. -/
lemma beta_ungroup (N Z U V : ℕ) (f : ℕ → ℝ) :
    ∑ h ∈ support N Z U V, beta N Z U V h*f h =
      ∑ t ∈ pairSet N Z U V, ((μ t.1:ℝ)*vonMangoldt t.2)*f (product t) := by
  unfold beta
  simp_rw [Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.sum_eq_single (product t)]
  · simp
  · intro h _ hn
    simp [Ne.symm hn]
  · intro hm
    exact (hm (Finset.mem_image.mpr ⟨t,ht,rfl⟩)).elim

lemma domain_facts {N Z W h : ℕ} (hh : h ∈ domain N Z W) :
    1 ≤ h ∧ h ≤ W ∧ Rough Z h ∧ h.Coprime N := by
  obtain ⟨hb,hc,hr⟩ := Finset.mem_filter.mp hh
  refine ⟨(Finset.mem_Icc.mp hb).1,(Finset.mem_Icc.mp hb).2,?_,hc⟩
  intro p hp hpZ hph
  have hpos : 0 < h := (Finset.mem_Icc.mp hb).1
  exact (Nat.not_lt_of_ge hpZ) (hr.2 p (Nat.mem_primeFactors.mpr ⟨hp,hph,hpos.ne'⟩))
lemma smooth_coprime {Z h a : ℕ} (ha : 0 < a) (hr : Rough Z h)
    (hs : ∀ p ∈ a.primeFactors, p ≤ Z) : h.Coprime a := by
  apply Nat.coprime_of_dvd
  intro p hp hd he
  exact hr p hp (hs p (Nat.mem_primeFactors.mpr ⟨hp,he,ha.ne'⟩)) hd
lemma support_facts {N Z U V h : ℕ} (hh : h ∈ support N Z U V) :
    1 ≤ h ∧ h ≤ U*V ∧ Rough Z h ∧ h.Coprime N := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨hd,hm,hc⟩ := pair_facts ht
  have d := domain_facts hd
  have m := domain_facts hm
  exact ⟨Nat.mul_pos d.1 m.1,Nat.mul_le_mul d.2.1 m.2.1,fun p hp hz hv =>
    (hp.dvd_mul.mp hv).elim (d.2.2.1 p hp hz) (m.2.2.1 p hp hz),d.2.2.2.mul_left m.2.2.2⟩

end
end GoldbachPreparation.TypeIWeights
