import Mathlib

open Finset Filter Topology
open scoped Classical
namespace FrontGrowth

noncomputable def good (m : ℕ) [NeZero m] :=
  univ.filter (fun a : ZMod m => IsUnit a ∧ IsUnit (2-a))

theorem step {p m : ℕ} [NeZero m] [NeZero p] (hp : p.Prime) (h : 2 < p)
    (hc : p.Coprime m) :
    #(good (p*m)) ≤ (p-2) * #(good m) := by
  let : Fact p.Prime := ⟨hp⟩
  let e := ZMod.chineseRemainder hc
  let s := ((univ : Finset (ZMod p)).erase 0).erase 2
  have ht : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) h
  have hs : #s = p-2 := by
    unfold s
    rw [card_erase_of_mem (by simp [ht]), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  rw [← hs, ← card_product]
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro a ha
  obtain ⟨hu,hv⟩ := (mem_filter.mp ha).2
  have h1 := hu.map ((RingHom.fst _ _).comp e.toRingHom)
  have h2 := hv.map ((RingHom.fst _ _).comp e.toRingHom)
  have h3 := hu.map ((RingHom.snd _ _).comp e.toRingHom)
  have h4 := hv.map ((RingHom.snd _ _).comp e.toRingHom)
  rw [map_sub, map_ofNat] at h2 h4
  change IsUnit (e a).1 at h1
  change IsUnit (2 - (e a).1) at h2
  refine mem_product.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, h3,h4⟩⟩
  exact mem_erase.mpr ⟨(sub_ne_zero.mp (isUnit_iff_ne_zero.mp h2)).symm,
    mem_erase.mpr ⟨isUnit_iff_ne_zero.mp h1, mem_univ _⟩⟩

theorem bound (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p) :
    ∃ m : ℕ, ∃ _ : NeZero m, m = ∏ p ∈ s, p ∧
      (1 + ∑ p ∈ s, (1:ℝ)/p) * #(good m) ≤ m.totient := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, inferInstance, by simp, ?_⟩
    have h : #(good 1) ≤ 1 := by simpa [ZMod.card] using (card_le_univ (good 1))
    simpa using (show (#(good 1) : ℝ) ≤ 1 by exact_mod_cast h)
  | @insert p s hn ih =>
    obtain ⟨hp,ht⟩ := hs p (mem_insert_self _ _)
    have h' : ∀ q ∈ s, Nat.Prime q ∧ 2 < q := fun q hq => hs q (mem_insert_of_mem hq)
    obtain ⟨m,hm,he,hb⟩ := ih h'
    let : NeZero p := ⟨hp.ne_zero⟩
    have hc : p.Coprime m := by
      rw [he, Nat.coprime_prod_right_iff]
      exact fun q hq => (Nat.coprime_primes hp (h' q hq).1).mpr (by rintro rfl; contradiction)
    refine ⟨p*m, inferInstance, by rw [prod_insert hn, he], ?_⟩
    rw [sum_insert hn, Nat.totient_mul hc, Nat.totient_prime hp, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hd : (#(good (p*m)) : ℝ) ≤ (p-2 : ℝ) * #(good m) := by
      have hh := (Nat.cast_le (α := ℝ)).mpr (step hp ht hc)
      simpa [Nat.cast_sub (by omega : 2 ≤ p)] using hh
    have hp' : (2:ℝ) < p := by exact_mod_cast ht
    have hu : (1:ℝ)/p * (p-2) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0:ℝ) < p)]
      linarith
    have hz : 0 ≤ ∑ q ∈ s, (1:ℝ)/q := by positivity
    apply le_trans (mul_le_mul_of_nonneg_left hd (by positivity))
    rw [← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (by linarith : (0:ℝ) ≤ p-1))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem sparse : ∃ m : ℕ, ∃ _ : NeZero m, 10000 * #(good m) < m.totient := by
  have big : ∃ s : Finset ℕ, (10002:ℝ) <
      ∑ p ∈ s, {p : ℕ | p.Prime}.indicator (fun n => (1:ℝ)/n) p := by
    by_contra! h
    apply not_summable_one_div_on_primes
    apply summable_of_sum_le _ h
    intro p
    simp only [Pi.zero_apply, Set.indicator]
    split <;> positivity
  obtain ⟨s,hs⟩ := big
  simp only [Set.indicator, Set.mem_ofPred_eq, ← sum_filter] at hs
  let t := s.filter Nat.Prime
  have ht : (10000:ℝ) < ∑ p ∈ t.erase 2, (1:ℝ)/p := by
    change (10002:ℝ) < ∑ p ∈ t, (1:ℝ)/p at hs
    by_cases h : 2 ∈ t
    · rw [← add_sum_erase t _ h] at hs
      simp only [Nat.cast_ofNat] at hs
      linarith
    · rw [erase_eq_of_notMem h]
      linarith
  obtain ⟨m,hm,_,hb⟩ := bound (t.erase 2) (by
    intro p hp
    obtain ⟨hn,hp⟩ := mem_erase.mp hp
    have h := (mem_filter.mp hp).2
    exact ⟨h,lt_of_le_of_ne h.two_le hn.symm⟩)
  refine ⟨m,hm,?_⟩
  have hg : 0 < #(good m) := card_pos.mpr ⟨1, by simp [good, show (2:ZMod m)-1=1 by ring]⟩
  have hi := lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (show (10000:ℝ) < 1 + ∑ p ∈ t.erase 2, (1:ℝ)/p by linarith)
    (show (0:ℝ) < #(good m) by exact_mod_cast hg)) hb
  exact_mod_cast hi

variable {m : ℕ} [NeZero m]

noncomputable def box (N : ℕ) (a : ZMod m) :=
  (Ioc 0 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = a)

noncomputable def large (N : ℕ) (a : ZMod m) := box N a \ range 262144

theorem density (a : ZMod m) (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (#(box ⌊x⌋₊ a) : ℝ) * Real.log x / x)
      atTop (𝓝 (m.totient : ℝ)⁻¹) := by
  have h : a.val.Coprime m := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using ha)
  simpa only [box, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] using
    Nat.tendsto_card_prime_modEq_mul_log_div_atTop h

theorem scale (m : ℕ) [NeZero m] :
    ∃ N K : ℕ, 2 ≤ N ∧ m*m ≤ K ∧ ∀ a : ZMod m, IsUnit a →
      K ≤ #(large N a) ∧ #(box (3*N) a) ≤ 24*K := by
  let c := (m.totient : ℝ)⁻¹
  have ht := Nat.totient_pos.mpr (NeZero.pos m)
  have hc : 0 < c := by unfold c; positivity
  have ev : ∀ᶠ x : ℝ in atTop, ∀ a : ZMod m, IsUnit a →
      c/2 < (#(box ⌊x⌋₊ a) : ℝ) * Real.log x / x ∧
      (#(box ⌊3*x⌋₊ a) : ℝ) * Real.log (3*x) / (3*x) < 2*c := by
    rw [eventually_all]
    intro a
    by_cases ha : IsUnit a
    · have h := density a ha
      have h3 : Tendsto (fun x : ℝ => 3*x) atTop atTop :=
        tendsto_id.const_mul_atTop (by norm_num)
      filter_upwards [h.eventually (lt_mem_nhds (show c/2 < c by linarith)),
        (h.comp h3).eventually (gt_mem_nhds (show c < 2*c by linarith))] with x hx hy
      exact fun _ => ⟨hx,hy⟩
    · exact Eventually.of_forall (by simp [ha])
  have sm : ∀ᶠ x : ℝ in atTop, ((m:ℝ)*m + 262144) * (Real.log x / x) < c/4 := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul ((m:ℝ)*m+262144)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity : 0 < c/4))
  obtain ⟨x, hx, he, hh⟩ := ((eventually_ge_atTop (2:ℝ)).and (ev.and sm)).exists
  let N := ⌊x⌋₊
  have hn : 2 ≤ N := Nat.le_floor (by norm_num; exact hx)
  have xp : 0 < x := by linarith
  have lp := Real.log_pos (show 1 < x by linarith)
  have sp : 0 < Real.log x / x := by positivity
  have low (a : ZMod m) (ha : IsUnit a) :
      c/4 + (m:ℝ)*m * (Real.log x / x) < (#(large N a):ℝ) * (Real.log x / x) := by
    have h : #(box N a) ≤ #(large N a) + 262144 := by
      simpa only [large, card_range] using
        (card_le_card_sdiff_add_card (s := box N a) (t := range 262144))
    have hr : (#(box N a):ℝ) ≤ #(large N a) + (262144:ℝ) := by exact_mod_cast h
    have hl := (he a ha).1
    rw [mul_div_assoc] at hl
    change c/2 < (#(box N a):ℝ) * (Real.log x / x) at hl
    linarith [mul_le_mul_of_nonneg_right hr sp.le]
  obtain ⟨u,_,hu⟩ := exists_min_image (univ : Finset (ZMod m)ˣ)
    (fun u => #(large N (u:ZMod m))) univ_nonempty
  let K := #(large N (u:ZMod m))
  have hl : c/4 + (m:ℝ)*m * (Real.log x / x) < (K:ℝ) * (Real.log x / x) := low _ u.isUnit
  have hk : (m:ℝ)*m ≤ K := le_of_mul_le_mul_right (by linarith) sp
  refine ⟨N,K,hn,by exact_mod_cast hk,fun a ha => ⟨?_,?_⟩⟩
  · simpa [K] using hu ha.unit (mem_univ _)
  have hN : 3*N ≤ ⌊3*x⌋₊ := Nat.le_floor (by push_cast; linarith [Nat.floor_le xp.le])
  have hsub : box (3*N) a ⊆ box ⌊3*x⌋₊ a :=
    filter_subset_filter _ (Ioc_subset_Ioc_right hN)
  have hh' := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub))
    (Real.log_le_log xp (by linarith : x ≤ 3*x)) lp.le (by positivity)
  have hu' := (div_lt_iff₀ (by positivity : 0 < 3*x)).mp (he a ha).2
  have hv : (#(box (3*N) a):ℝ) * (Real.log x / x) ≤ 6*c := by
    rw [← mul_div_assoc, div_le_iff₀ xp]
    linarith
  have hr : (#(box (3*N) a):ℝ) ≤ 24*K := by
    apply le_of_mul_le_mul_right _ sp
    linarith [show 0 ≤ (m:ℝ)*m * (Real.log x / x) by positivity]
  exact_mod_cast hr

noncomputable def pairs (N : ℕ) (r : ZMod m) (d : ℕ) :=
  ((Ioc 0 N) ×ˢ (Ioc 0 N)).filter (fun z : ℕ × ℕ =>
    z.1.Prime ∧ z.2.Prime ∧ d ≤ z.1 ∧ d ≤ z.2 ∧ (z.1 : ZMod m) + z.2 = r)

theorem splitPairs (N d : ℕ) (r : ZMod m) :
    #(pairs N r d) = ∑ a : ZMod m, #(box N a \ range d) * #(box N (r-a) \ range d) := by
  rw [card_eq_sum_card_fiberwise (f := fun z : ℕ × ℕ => (z.1 : ZMod m))
    (t := univ) (by intro z _; exact mem_univ _)]
  apply sum_congr rfl
  intro a _
  rw [← card_product]
  congr 1
  ext ⟨p,q⟩
  simp only [pairs, box, mem_filter, mem_product]
  have eq : (p:ZMod m) + q = r ↔ (q:ZMod m) = r-p := by
    rw [add_comm, eq_sub_iff_add_eq]
  rw [eq]
  grind

theorem lower {N K : ℕ} (h : ∀ a : ZMod m, IsUnit a → K ≤ #(large N a)) :
    m.totient * (K*K) ≤ #(pairs N (0:ZMod m) 262144) := by
  rw [splitPairs]
  let s := (univ : Finset (ZMod m)ˣ).image (fun u : (ZMod m)ˣ => u.val)
  have hs : #s = m.totient := by
    unfold s
    rw [card_image_of_injective _ Units.val_injective, card_univ,
      ZMod.card_units_eq_totient]
  rw [← hs, ← smul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ s))
  apply sum_le_sum
  intro a ha
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  rw [zero_sub]
  exact Nat.mul_le_mul (h _ u.isUnit) (h _ u.isUnit.neg)

theorem small (N : ℕ) (a : ZMod m) (ha : ¬IsUnit a) : #(box N a) ≤ m := by
  have h : box N a ⊆ Ioc 0 m := by
    intro p hp
    obtain ⟨ht,hp,he⟩ := mem_filter.mp hp
    rw [← he, ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd, not_not] at ha
    exact mem_Ioc.mpr ⟨hp.pos, Nat.le_of_dvd (NeZero.pos m) ha⟩
  simpa using card_le_card h

theorem upper {N K : ℕ} (hk : m*m ≤ K)
    (h : ∀ a : ZMod m, IsUnit a → #(box (3*N) a) ≤ 24*K) :
    #(pairs (3*N) (2:ZMod m) 0) ≤ #(good m) * (24*K*(24*K)) + 24*(K*K) := by
  rw [splitPairs]
  simp only [range_zero, sdiff_empty]
  have hm := NeZero.pos m
  have hall (a : ZMod m) : #(box (3*N) a) ≤ 24*K := by
    by_cases ha : IsUnit a
    · exact h _ ha
    · exact (small _ _ ha).trans (by nlinarith)
  let F := fun a : ZMod m => if IsUnit a ∧ IsUnit (2-a) then 24*K*(24*K) else 0
  calc
    _ ≤ ∑ a : ZMod m, (F a + m*(24*K)) := by
      apply sum_le_sum
      intro a _
      unfold F
      split
      · exact le_add_right (Nat.mul_le_mul (hall _) (hall _))
      · rename_i hn
        rw [zero_add]
        by_cases ha : IsUnit a
        · rw [mul_comm m]
          exact Nat.mul_le_mul (hall _) (small _ _ (fun hb => hn ⟨ha,hb⟩))
        · exact Nat.mul_le_mul (small _ _ ha) (hall _)
    _ ≤ _ := by
      unfold F
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, ZMod.card,
        smul_eq_mul, smul_eq_mul]
      apply Nat.add_le_add_left
      nlinarith [Nat.mul_le_mul_right K hk]

def front (n t : ℕ) :=
  let P := (range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
  (range (n+1)).filter (fun x =>
    (∃ p ∈ P, Nat.dist x p ≤ t) ∧ (∃ q ∈ P, Nat.dist x (n-q) ≤ t))

theorem reach (m N n : ℕ) [NeZero m] :
    #((pairs N (0:ZMod m) 262144).filter (fun z => z.1+z.2+2 = n)) ≤ #(front n 1) := by
  apply card_le_card_of_injOn (fun z => z.1+1)
  · rintro ⟨p,q⟩ hz
    simp only [mem_coe, mem_filter, pairs, mem_product, mem_Ioc] at hz
    obtain ⟨⟨_,hp,hq,hp',hq',_⟩,he⟩ := hz
    simp only [mem_coe, front, mem_filter, mem_range, Nat.dist]
    exact ⟨by omega, ⟨p, ⟨by omega, by omega, hp⟩, by omega⟩,
      q, ⟨by omega, by omega, hq⟩, by omega⟩
  · rintro ⟨p,q⟩ h ⟨r,s⟩ k e
    simp only [mem_coe, mem_filter, Prod.mk.injEq] at h k ⊢
    dsimp at e
    omega

theorem exactPairs {N n : ℕ} (hn : n ≤ 3*N) (hr : (n:ZMod m) = 2) :
    #(front n 0) ≤ #((pairs (3*N) (2:ZMod m) 0).filter (fun z => z.1+z.2 = n)) := by
  apply card_le_card_of_injOn (fun x => (x,n-x)) _ (fun _ _ _ _ he => (Prod.mk.inj he).1)
  intro x hx
  simp only [mem_coe, front, mem_filter, mem_range, Nat.dist] at hx
  obtain ⟨_,⟨p,⟨hp,hp',pp⟩,ep⟩,q,⟨hq,hq',pq⟩,eq⟩ := hx
  have e : x = p := by omega
  have f : n-p = q := by omega
  have g : p+q = n := by omega
  simp only [mem_coe, mem_filter, pairs, mem_product, mem_Ioc, f, e]
  exact ⟨⟨⟨⟨pp.pos, by omega⟩,pq.pos,by omega⟩,pp,pq,Nat.zero_le _,Nat.zero_le _,
    by rw [← Nat.cast_add, g, hr]⟩,g⟩

theorem aggregate (m N : ℕ) [NeZero m] (hn : 2 ≤ N)
    (growth : ∀ n : ℕ, 262144 ≤ n → Even n → #(front n 1) ≤ 8 * #(front n 0)) :
    #(pairs N (0:ZMod m) 262144) ≤ 8 * #(pairs (3*N) (2:ZMod m) 0) := by
  let s := (range (3*N+1)).filter (fun n : ℕ => 262144 ≤ n ∧ Even n ∧ (n:ZMod m) = 2)
  have hm : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2+2)
      ↑(pairs N (0:ZMod m) 262144) ↑s := by
    rintro ⟨p,q⟩ h
    simp only [mem_coe, pairs, mem_filter, mem_product, mem_Ioc] at h
    obtain ⟨⟨⟨_,hp⟩,_,hq⟩,pp,pq,dp,dq,he⟩ := h
    simp only [mem_coe, s, mem_filter, mem_range]
    refine ⟨by omega, by omega, ?_, by push_cast; rw [he, zero_add]⟩
    obtain ⟨a,ha⟩ := pp.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := pq.odd_of_ne_two (by omega)
    exact ⟨a+b+2, by omega⟩
  rw [card_eq_sum_card_fiberwise hm]
  let t := pairs (3*N) (2:ZMod m) 0
  let f := fun z : ℕ × ℕ => z.1+z.2
  have hi : (∑ n ∈ s, #(t.filter (fun z => f z = n))) ≤ #t := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  apply le_trans _ (Nat.mul_le_mul_left 8 hi)
  rw [mul_sum]
  apply sum_le_sum
  intro n hn'
  obtain ⟨h,hd,he,hr⟩ := mem_filter.mp hn'
  exact (reach m N n).trans ((growth n hd he).trans
    (Nat.mul_le_mul_left 8 (exactPairs (Nat.le_of_lt_succ (mem_range.mp h)) hr)))

theorem impossible (growth : ∀ n : ℕ, 262144 ≤ n → Even n →
    #(front n 1) ≤ 8 * #(front n 0)) : False := by
  obtain ⟨m,hm,hs⟩ := sparse
  obtain ⟨N,K,hn,hk,h⟩ := scale m
  have lo := lower (fun a ha => (h a ha).1)
  have hi := upper hk (fun a ha => (h a ha).2)
  have H := lo.trans ((aggregate m N hn growth).trans (Nat.mul_le_mul_left 8 hi))
  have hm' := NeZero.pos m
  have kp : 0 < K := lt_of_lt_of_le (Nat.mul_pos hm' hm') hk
  have hg : 0 < #(good m) := card_pos.mpr ⟨1, by simp [good, show (2:ZMod m)-1=1 by ring]⟩
  have hlt : 8*(#(good m)*576+24) < m.totient := by omega
  have hh := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos kp kp)
  linarith

end FrontGrowth

open FrontGrowth

theorem Conjectures.Cuts.Refutefa800e206555fef22a30c34e : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let H := fun t : ℕ => ((Finset.range (n+1)).filter (fun x =>
        (∃ p ∈ P, Nat.dist x p ≤ t) ∧ (∃ q ∈ P, Nat.dist x (n-q) ≤ t))).card
      ∀ t : ℕ, t ≤ n → H (2*t+1) ≤ 8*H t) := by
  intro h
  apply impossible
  intro n hn he
  exact h n hn he 0 (Nat.zero_le _)
