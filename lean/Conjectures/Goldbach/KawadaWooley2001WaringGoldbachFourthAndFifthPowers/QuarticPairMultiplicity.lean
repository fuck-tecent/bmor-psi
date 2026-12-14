import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevFactorCut
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticRanges

namespace KawadaWooley.QuarticRanges
open Finset QuarticRootFiber
open scoped Classical
noncomputable section

private def residue (q n : ℕ) : (ZMod q)ˣ :=
  if h : n.Coprime q then ZMod.unitOfCoprime n h else 1

private theorem residue_val {q n : ℕ} (hn : n.Coprime q) : (residue q n : ZMod q)=n := by
  rw [residue,dite_eq_left hn,ZMod.coe_unitOfCoprime]

private theorem coprime_sum {x y n : ℕ} (h : x.Coprime y) (he : x^4+y^4=n) :
    x.Coprime n ∧ y.Coprime n := by
  subst n
  exact ⟨(Nat.coprime_add_iff_right (dvd_pow_self x (by decide : 4≠0))).mpr (h.pow_right 4),
    (Nat.coprime_add_iff_left (dvd_pow_self y (by decide : 4≠0))).mpr (h.symm.pow_right 4)⟩

private def ratio (q : ℕ) (p : ℕ×ℕ) : (ZMod q)ˣ := residue q p.1 / residue q p.2

private theorem ratio_pow {n : ℕ} {p : ℕ×ℕ} (hc : p.1.Coprime p.2) (h : p.1^4+p.2^4=n) :
    (ratio n p)^4 = -1 := by
  obtain ⟨hx,hy⟩ := coprime_sum hc h
  rw [ratio,div_pow,div_eq_iff_eq_mul]
  apply Units.ext
  have he : ((p.1:ZMod n)^4+(p.2:ZMod n)^4)=0 := by
    exact_mod_cast (show ((p.1^4+p.2^4:ℕ):ZMod n)=0 by rw [h,ZMod.natCast_self])
  simpa only [Units.val_pow_eq_pow_val,Units.val_mul,residue_val hx,residue_val hy,
    Units.val_neg,Units.val_one,neg_one_mul] using eq_neg_of_add_eq_zero_left he

private theorem cross_lt {x y n : ℕ} (hx : x^2<n) (hy : y^2<n) : x*y<n := by
  rcases le_total x y with h|h
  · exact (Nat.mul_le_mul_right y h).trans_lt (by simpa [pow_two] using hy)
  · exact (Nat.mul_le_mul_left x h).trans_lt (by simpa [pow_two] using hx)

private theorem square_lt {x y n : ℕ} (hx : 0<x) (hy : 0<y) (h : x^4+y^4=n) :
    x^2<n ∧ y^2<n := by
  have h1 := Nat.pow_le_pow_right hx (by decide : 2≤4)
  have h2 := Nat.pow_le_pow_right hy (by decide : 2≤4)
  have h3 : 0<x^4 := pow_pos hx _
  have h4 : 0<y^4 := pow_pos hy _
  omega

private theorem primitive_bound (S : Finset (ℕ×ℕ)) (n : ℕ)
    (hS : ∀ p∈S, 0<p.1 ∧ 0<p.2 ∧ p.1.Coprime p.2 ∧ p.1^4+p.2^4=n) :
    S.card ≤ n.divisors.card^4 := by
  rcases S.eq_empty_or_nonempty with h|⟨p₀,h₀⟩
  · simp [h]
  obtain ⟨hx₀,hy₀,hc₀,he₀⟩ := hS p₀ h₀
  have hn : 0<n := by rw [← he₀]; positivity
  let : NeZero n := ⟨hn.ne'⟩
  apply le_trans _ ((fiber_card_le_fourth_roots (ratio n p₀)).trans (fourth_roots_le_divisors n))
  apply card_le_card_of_injOn (ratio n)
  · intro p hp
    obtain ⟨_,_,hc,he⟩ := hS p hp
    simp only [Finset.mem_coe,mem_filter,mem_univ,true_and]
    exact (ratio_pow hc he).trans (ratio_pow hc₀ he₀).symm
  · intro p hp t ht hu
    obtain ⟨hx,hy,hc,he⟩ := hS p hp
    obtain ⟨hx',hy',hc',he'⟩ := hS t ht
    obtain ⟨hxn,hyn⟩ := coprime_sum hc he
    obtain ⟨hxn',hyn'⟩ := coprime_sum hc' he'
    obtain ⟨hs,hs'⟩ := square_lt hx hy he
    obtain ⟨hts,hts'⟩ := square_lt hx' hy' he'
    have hcros := div_eq_div_iff_mul_eq_mul.mp (show residue n p.1 / residue n p.2 =
      residue n t.1 / residue n t.2 from hu)
    have hcros' := congrArg (fun u : (ZMod n)ˣ => (u:ZMod n)) hcros
    simp only [Units.val_mul,residue_val hxn,residue_val hyn,residue_val hxn',residue_val hyn'] at hcros'
    have hmod : ((p.1*t.2:ℕ):ZMod n)=((t.1*p.2:ℕ):ZMod n) := by push_cast; exact hcros'
    have hnat := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt (cross_lt hs hts'),ZMod.val_natCast_of_lt (cross_lt hts hs')] at hnat
    have hpow := congrArg (fun z : ℕ => z^4) hnat
    simp only [mul_pow] at hpow
    have hh : p.1^4*n=t.1^4*n := by
      calc
        _ = p.1^4*(t.1^4+t.2^4) := by rw [he']
        _ = t.1^4*(p.1^4+p.2^4) := by rw [Nat.mul_add,Nat.mul_add,hpow,Nat.mul_comm (p.1^4)]
        _ = _ := by rw [he]
    have hxx := Nat.eq_of_mul_eq_mul_right hn hh
    have hyy : p.2^4=t.2^4 := by omega
    exact Prod.ext (Nat.pow_left_injective (by decide : 4≠0) hxx)
      (Nat.pow_left_injective (by decide : 4≠0) hyy)

/-- A fixed sum of two positive fourth powers has at most τ(n)^5 ordered representations. -/
theorem quartic_pair_divisor_bound (S : Finset (ℕ×ℕ)) (n : ℕ)
    (hS : ∀ p∈S, 0<p.1 ∧ 0<p.2 ∧ p.1^4+p.2^4=n) :
    S.card ≤ n.divisors.card^5 := by
  rcases S.eq_empty_or_nonempty with he|⟨p₀,h₀⟩
  · simp [he]
  obtain ⟨hx₀,hy₀,he₀⟩ := hS p₀ h₀
  have hn : 0<n := by rw [← he₀]; positivity
  let G (p : ℕ×ℕ) := p.1.gcd p.2
  have hG (p : ℕ×ℕ) (hp : p∈S) : G p∈n.divisors := by
    refine Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩
    rw [← (hS p hp).2.2]
    exact dvd_add ((Nat.gcd_dvd_left _ _).trans (dvd_pow_self _ (by decide : 4≠0)))
      ((Nat.gcd_dvd_right _ _).trans (dvd_pow_self _ (by decide : 4≠0)))
  rw [card_eq_sum_card_fiberwise hG]
  calc
    _ ≤ ∑ _g ∈ n.divisors, n.divisors.card^4 := by
      refine sum_le_sum fun g hg => ?_
      let F := S.filter fun p => G p=g
      change F.card ≤ _
      rcases F.eq_empty_or_nonempty with he|⟨t,ht⟩
      · simp [he]
      let π (p : ℕ×ℕ) : ℕ×ℕ := (p.1/g,p.2/g)
      have hgpos := Nat.pos_of_mem_divisors hg
      have hback (p : ℕ×ℕ) (hp : p∈F) : g*(π p).1=p.1 ∧ g*(π p).2=p.2 := by
        have hid : p.1.gcd p.2=g := (mem_filter.mp hp).2
        exact ⟨Nat.mul_div_cancel' (hid ▸ Nat.gcd_dvd_left p.1 p.2),
          Nat.mul_div_cancel' (hid ▸ Nat.gcd_dvd_right p.1 p.2)⟩
      have hnorm (p : ℕ×ℕ) (hp : p∈F) : g^4*((π p).1^4+(π p).2^4)=n := by
        obtain ⟨ha,hb⟩ := hback p hp
        rw [Nat.mul_add,← mul_pow,← mul_pow,ha,hb,(hS p (mem_filter.mp hp).1).2.2]
      have hdiv : n/g^4∣n := by
        refine ⟨g^4,?_⟩
        rw [← hnorm t ht,Nat.mul_div_cancel_left _ (pow_pos hgpos _),Nat.mul_comm]
      calc
        _ ≤ (F.image π).card := by
          apply card_le_card_of_injOn π (fun p hp => mem_image_of_mem π hp)
          intro p hp t ht h
          obtain ⟨ha,hb⟩ := hback p hp
          obtain ⟨hc,hd⟩ := hback t ht
          exact Prod.ext (by rw [← ha,← hc,h]) (by rw [← hb,← hd,h])
        _ ≤ (n/g^4).divisors.card^4 := by
          apply primitive_bound
          intro v hv
          obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
          obtain ⟨hx,hy,_⟩ := hS p (mem_filter.mp hp).1
          obtain ⟨ha,hb⟩ := hback p hp
          have hid : p.1.gcd p.2=g := (mem_filter.mp hp).2
          refine ⟨Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ha; omega),
            Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hb; omega),?_,?_⟩
          · change (p.1/g).Coprime (p.2/g)
            rw [← hid]
            exact Nat.coprime_div_gcd_div_gcd (hid.symm ▸ hgpos)
          · rw [← hnorm p hp,Nat.mul_div_cancel_left _ (pow_pos hgpos _)]
        _ ≤ n.divisors.card^4 := Nat.pow_le_pow_left
          (card_le_card (Nat.divisors_subset_of_dvd hn.ne' hdiv)) _
    _ = _ := by simp [pow_succ,Nat.mul_comm]

/-- Uniform multiplicity for the two equal short ranges of the quartic terminal mean. -/
theorem quartic_pair_multiplicity {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ Y : ℝ, 1≤Y → ∀ n : ℕ,
      (((dyadic Y ×ˢ dyadic Y).filter (fun p => p.1^4+p.2^4=n)).card : ℝ) ≤ C*Y^ε := by
  have hd : 0<ε/20 := by positivity
  obtain ⟨C,hC,hdiv⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow hd
  refine ⟨C^5*(32:ℝ)^(ε/4),by positivity,?_⟩
  intro Y hY n
  let S := (dyadic Y ×ˢ dyadic Y).filter (fun p => p.1^4+p.2^4=n)
  change (S.card:ℝ)≤_
  have hY0 : 0≤Y := by linarith
  rcases S.eq_empty_or_nonempty with he|⟨t,ht⟩
  · simp only [he,card_empty,Nat.cast_zero]
    positivity
  have hcoords (p : ℕ×ℕ) (hp : p∈S) : 0<p.1 ∧ 0<p.2 ∧ p.1^4+p.2^4=n := by
    obtain ⟨h,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1,
      (Nat.zero_le _).trans_lt (mem_Ioc.mp hb).1,he⟩
  obtain ⟨hx,hy,he⟩ := hcoords t ht
  have hn : 0<n := by rw [← he]; positivity
  have hco (a : ℕ) (ha : a∈dyadic Y) : (a:ℝ)≤2*Y := by
    exact (Nat.cast_le.mpr (mem_Ioc.mp ha).2).trans (Nat.floor_le (by positivity))
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp ht).1
  have hsize : (n:ℝ)≤32*Y^4 := by
    rw [← he]
    push_cast
    calc
      _ ≤ (2*Y)^4+(2*Y)^4 := add_le_add
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hco _ ha) _) (pow_le_pow_left₀ (Nat.cast_nonneg _) (hco _ hb) _)
      _ = _ := by ring
  calc
    _ ≤ (n.divisors.card:ℝ)^5 := by exact_mod_cast quartic_pair_divisor_bound S n hcoords
    _ ≤ (C*(n:ℝ)^(ε/20))^5 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv n hn) _
    _ = C^5*(n:ℝ)^(ε/4) := by
      rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
        show ε/20*(5:ℕ)=ε/4 by norm_num; ring]
    _ ≤ C^5*(32*Y^4)^(ε/4) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hY0]
      norm_num
      ring_nf

end
end KawadaWooley.QuarticRanges
