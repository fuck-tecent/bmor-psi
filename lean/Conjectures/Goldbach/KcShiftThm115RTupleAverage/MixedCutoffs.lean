import Conjectures.Goldbach.KcShiftThm115RTupleAverage.Brun

import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SmallEulerWeights

open Finset Filter KcShiftP71 KcShiftP71.TypeI

namespace KcShiftTuple

/-- A Chinese remainder representative encodes the two cutoffs of Lemma 15.3
in one tuple. It preserves the roughness test and the exact Euler root sets. -/
theorem mixed_cutoff_coefficient (a b P T : ℕ) (N : ℤ) (hPT : P.Coprime T)
    (hNT : N.natAbs.Coprime T) :
    let v := fun (a q : ℕ) => (a : ℤ)*q+N
    ∃ c : ℕ, (∀ q, (v a q*v c q).natAbs.Coprime (P*T) ↔
      (v a q).natAbs.Coprime (P*T) ∧ (v b q).natAbs.Coprime P) ∧
      (∀ p, p.Prime → p ∣ P → roots N ![a,c] p = roots N ![a,b] p) ∧
      (∀ p, p.Prime → p ∣ T → roots N ![a,c] p = roots N ![a] p) := by
  classical
  intro v
  let c := (Nat.chineseRemainder hPT b 0).val
  have low (p : ℕ) (hd : p ∣ P) (q : ℕ) : p ∣ (v c q).natAbs ↔ p ∣ (v b q).natAbs := by
    have he := (ZMod.natCast_eq_natCast_iff c b p).mpr ((Nat.chineseRemainder hPT b 0).property.1.of_dvd hd)
    rw [← Int.ofNat_dvd_left, ← Int.ofNat_dvd_left, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [v,he]
  have high (p : ℕ) (hp : p.Prime) (hd : p ∣ T) (q : ℕ) : ¬ p ∣ (v c q).natAbs := by
    have he := (ZMod.natCast_eq_natCast_iff c 0 p).mpr ((Nat.chineseRemainder hPT b 0).property.2.of_dvd hd)
    have hN : (N : ZMod p) ≠ 0 := by
      intro h
      have h' := (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd N p).mp h))
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hNT h' hd)
    rw [← Int.ofNat_dvd_left, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [v,he] using hN
  have copL (q : ℕ) : (v c q).natAbs.Coprime P ↔ (v b q).natAbs.Coprime P := by
    constructor
    · intro h
      exact Nat.coprime_of_dvd (fun p hp h₁ h₂ => hp.ne_one (Nat.eq_one_of_dvd_coprimes h ((low p h₂ q).mpr h₁) h₂))
    · intro h
      exact Nat.coprime_of_dvd (fun p hp h₁ h₂ => hp.ne_one (Nat.eq_one_of_dvd_coprimes h ((low p h₂ q).mp h₁) h₂))
  have copT (q : ℕ) : (v c q).natAbs.Coprime T := Nat.coprime_of_dvd (fun p hp h₁ h₂ => high p hp h₂ q h₁)
  have two (p : ℕ) (hp : p.Prime) (u : ℕ) (h : u < p) (d : ℕ) :
      u ∈ roots N ![a,d] p ↔ u.Coprime p ∧ (p ∣ (v a u).natAbs ∨ p ∣ (v d u).natAbs) := by
    have hh := mem_roots_mod (q := u) hp.pos N ![a,d]
    simpa [Nat.mod_eq_of_lt h, Fin.prod_univ_two,Int.natAbs_mul,hp.dvd_mul,v] using hh
  have outside {r : ℕ} (f : Fin r → ℕ) (p u : ℕ) (h : ¬ u < p) : u ∉ roots N f p := by simp [roots,h]
  refine ⟨c,?_,?_,?_⟩
  · intro q
    simp only [Int.natAbs_mul,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,copL q]
    have := copT q
    tauto
  · intro p hp hd
    ext u
    by_cases hu : u < p
    · rw [two p hp u hu,two p hp u hu,low p hd u]
    · simp [outside _ _ _ hu]
  · intro p hp hd
    ext u
    by_cases hu : u < p
    · rw [two p hp u hu]
      have hh := mem_roots_mod (q := u) hp.pos N ![a]
      simpa [Nat.mod_eq_of_lt hu, Fin.prod_univ_one,high p hp hd u,v] using hh.symm
    · simp [outside _ _ _ hu]


private noncomputable def usable (z : ℝ) (N : ℤ) : Finset ℕ := (primesTo z).filter (fun p : ℕ => ¬ (p:ℤ) ∣ N)

private theorem mem_usable {z : ℝ} (hz : 0 ≤ z) (N : ℤ) (p : ℕ) :
    p ∈ usable z N ↔ p.Prime ∧ (p:ℝ) ≤ z ∧ ¬ (p:ℤ) ∣ N := by
  simp only [usable,primesTo,mem_filter,mem_Ioc,Nat.le_floor_iff hz]
  constructor
  · tauto
  · rintro ⟨hp,hz,hN⟩; exact ⟨⟨⟨hp.pos,hz⟩,hp⟩,hN⟩

private theorem rough_usable {z : ℝ} (hz : 0 ≤ z) {a q n : ℕ} {N : ℤ} (hN : N ≠ 0)
    (hc : a.Coprime N.natAbs) (hq : q.Prime) (hqN : N.natAbs < q) (hn : n ≠ 0)
    (he : (n:ℤ) = (a:ℤ)*q+N) :
    Rz z n = if n.Coprime (∏ p ∈ usable z N,p) then 1 else 0 := by
  classical
  let P := ∏ p ∈ usable z N,p
  have hpf : P.primeFactors = usable z N := Nat.primeFactors_prod (fun p h => ((mem_usable hz N p).mp h).1)
  have hP : 0 < P := prod_pos (fun p h => ((mem_usable hz N p).mp h).1.pos)
  have hr : Rz z n = 1 ↔ n.Coprime P := by
    rw [Rz_eq_one_iff _ hn]
    constructor
    · intro hh
      apply Nat.coprime_of_dvd
      intro p hp hd hpd
      have hps := Nat.mem_primeFactors.mpr ⟨hp,hpd,hP.ne'⟩
      rw [hpf] at hps
      exact (hh p hp hd).not_ge ((mem_usable hz N p).mp hps).2.1
    · intro hh p hp hd
      by_contra! hlt
      have hN' : ¬(p:ℤ) ∣ N := by
        intro h
        have hv := Int.natCast_dvd_natCast.mpr hd
        rw [he] at hv
        exact not_dvd_of_dvd_aN hN hc hq hqN hp hv (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp h) _)
      have hf := (mem_usable hz N p).mpr ⟨hp,hlt,hN'⟩
      rw [←hpf] at hf
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hh hd (Nat.dvd_of_mem_primeFactors hf))
  change Rz z n = if n.Coprime P then 1 else 0
  split_ifs with h
  · exact hr.mpr h
  · exact (Rz_eq_zero_or_one z n).resolve_right (fun hh => h (hr.mp hh))

private theorem local_no_N {r p : ℕ} (hp : p.Prime) {N : ℤ} (hd : (p:ℤ) ∣ N)
    (a : Fin r → ℕ) (hcop : ∀ i, (a i).Coprime N.natAbs) : roots N a p = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  simp only [roots,mem_filter] at hu
  obtain ⟨_,hcu,hv⟩ := hu
  obtain ⟨i,_,hi⟩ := ((Nat.prime_iff_prime_int.mp hp).dvd_finsetProd_iff _).mp (Int.dvd_of_emod_eq_zero hv)
  have h : (p:ℤ) ∣ (a i:ℤ)*u := (Int.dvd_add_left hd).mp hi
  rcases hp.dvd_mul.mp (by exact_mod_cast h : p ∣ a i*u) with ha | hu
  · exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (hcop i) ha (Int.ofNat_dvd_left.mp hd))
  · exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcu hu (dvd_refl _))

/-- A single squarefree modulus simultaneously realizes the sieve indicators
and the low and high local factors for either of the two correlations. -/
theorem pair_sieve_choice (full : Bool) (a b : ℕ) {N : ℤ} (hN : N ≠ 0)
    (ha : a.Coprime N.natAbs) (hb : b.Coprime N.natAbs) {w z : ℝ}
    (hw : 2 ≤ w) (hwz : w ≤ z) (hNw : (N.natAbs:ℝ) ≤ w) :
    ∃ b' P : ℕ, (full = true → b'=b) ∧ Squarefree P ∧
    (∀ p ∈ P.primeFactors, (p:ℝ) ≤ z ∧ ¬ (p:ℤ) ∣ N) ∧
    (∀ q : ℕ, q.Prime → z < (q:ℝ) → q.Coprime P) ∧
    (∀ q n m : ℕ, q.Prime → z < (q:ℝ) → n ≠ 0 → m ≠ 0 → (n:ℤ) = (a:ℤ)*q+N → (m:ℤ) = (b:ℤ)*q+N →
      Rz z n*(if full then Rz z m else Rz w m) =
        if (((a:ℤ)*q+N)*((b':ℤ)*q+N)).natAbs.Coprime P then 1 else 0) ∧
    (∏ p ∈ P.primeFactors, (1-((roots N ![a,b'] p).card:ℝ)/((p:ℝ)-1))) =
      (∏ p ∈ primesTo w, (1-((roots N ![a,b] p).card:ℝ)/((p:ℝ)-1))) *
      (∏ p ∈ primesTo z \ primesTo w, (1-((if full then roots N ![a,b] p else roots N ![a] p).card:ℝ)/((p:ℝ)-1))) := by
  classical
  let S := usable w N
  let T := primesTo z \ primesTo w
  let P := ∏ p ∈ S,p
  let V := ∏ p ∈ T,p
  have hw0 : 0 ≤ w := by linarith
  have hz0 := hw0.trans hwz
  have hsub : primesTo w ⊆ primesTo z := by
    apply filter_subset_filter
    intro p hp; exact mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,(mem_Ioc.mp hp).2.trans (Nat.floor_mono hwz)⟩
  have hsp (p) (h : p ∈ S) := ((mem_usable hw0 N p).mp h).1
  have htp (p) (h : p ∈ T) := (mem_filter.mp (mem_sdiff.mp h).1).2
  have htN (p : ℕ) (hp : p ∈ T) : ¬(p:ℤ) ∣ N := by
    intro hd
    apply (mem_sdiff.mp hp).2
    have hpp := htp p hp
    have hle : (p:ℝ) ≤ w := (by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) (Int.ofNat_dvd_left.mp hd) : (p:ℝ) ≤ N.natAbs).trans hNw
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpp.pos,Nat.le_floor hle⟩,hpp⟩
  have hst : Disjoint S T := disjoint_left.mpr fun p hS hT => (mem_sdiff.mp hT).2 (mem_filter.mp hS).1
  have hun : S ∪ T = usable z N := by
    ext p
    rw [mem_union]
    constructor
    · rintro (h|h)
      · exact mem_filter.mpr ⟨hsub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,htN p h⟩
    · intro h
      by_cases hp : p ∈ primesTo w
      · exact Or.inl (mem_filter.mpr ⟨hp,(mem_filter.mp h).2⟩)
      · exact Or.inr (mem_sdiff.mpr ⟨(mem_filter.mp h).1,hp⟩)
  have hprod : P*V = ∏ p ∈ usable z N,p := by rw [←hun,prod_union hst]
  have hpf : (P*V).primeFactors = usable z N := hprod ▸ Nat.primeFactors_prod (fun p h => ((mem_usable hz0 N p).mp h).1)
  have hsq : Squarefree (P*V) := by
    rw [hprod]; have h := Nat.squarefree_prod_primeFactors (P*V); rwa [hpf] at h
  have hdP : P.Coprime V := by
    apply Nat.coprime_of_dvd; intro p hp h₁ h₂
    have h₁' : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,h₁,(prod_pos fun p hp => (hsp p hp).pos).ne'⟩
    have h₂' : p ∈ V.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,h₂,(prod_pos fun p hp => (htp p hp).pos).ne'⟩
    rw [show P.primeFactors = S from Nat.primeFactors_prod hsp] at h₁'
    rw [show V.primeFactors = T from Nat.primeFactors_prod htp] at h₂'
    exact disjoint_left.mp hst h₁' h₂'
  have hNV : N.natAbs.Coprime V := by
    apply Nat.coprime_of_dvd; intro p hp hd hV
    have hf : p ∈ V.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hV,(prod_pos fun p hp => (htp p hp).pos).ne'⟩
    rw [show V.primeFactors = T from Nat.primeFactors_prod htp] at hf
    exact htN p hf (Int.ofNat_dvd_left.mpr hd)
  obtain ⟨c,hcop,hl,hh⟩ := mixed_cutoff_coefficient a b P V N hdP hNV
  let b' := if full then b else c
  refine ⟨b',P*V,fun h => by simp [b',h],hsq,fun p hp => ((mem_usable hz0 N p).mp (hpf ▸ hp)).2,?_,?_,?_⟩
  · intro q hq hqz
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    have hf := Nat.mem_primeFactors.mpr ⟨hq,hd,hsq.ne_zero⟩
    exact hqz.not_ge ((mem_usable hz0 N q).mp (hpf ▸ hf)).2.1
  · intro q n m hq hqz hn hm h₁ h₂
    have hqN : N.natAbs < q := by exact_mod_cast hNw.trans_lt (hwz.trans_lt hqz)
    have hAbs {t s : ℕ} (he : (s:ℤ)=(t:ℤ)*q+N) : ((t:ℤ)*q+N).natAbs=s := by rw [←he]; simp
    rw [rough_usable hz0 hN ha hq hqN hn h₁,←hprod]
    cases full
    · simp only [Bool.false_eq_true,↓reduceIte,b']
      rw [rough_usable hw0 hN hb hq hqN hm h₂]
      have h := hcop q
      dsimp only at h
      rw [hAbs h₁,hAbs h₂] at h
      simp only [h]; split_ifs <;> first | (exfalso; tauto) | norm_num
    · simp only [↓reduceIte,b']
      rw [rough_usable hz0 hN hb hq hqN hm h₂,←hprod,Int.natAbs_mul,hAbs h₁,hAbs h₂]
      simp only [Nat.coprime_mul_iff_left]
      split_ifs <;> first | (exfalso; tauto) | norm_num
  · rw [hpf,←hun,prod_union hst]
    congr 1
    · calc _ = ∏ p ∈ S, (1-((roots N ![a,b] p).card:ℝ)/((p:ℝ)-1)) := by
             apply prod_congr rfl; intro p hp
             cases full
             · simp [b',hl p (hsp p hp) (dvd_prod_of_mem id hp)]
             · rfl
           _ = _ := by
             apply prod_subset (filter_subset _ _)
             intro p hp hd
             have hh : (p:ℤ) ∣ N := by by_contra h; exact hd (mem_filter.mpr ⟨hp,h⟩)
             rw [local_no_N (mem_filter.mp hp).2 hh ![a,b] (by intro i; fin_cases i <;> first | exact ha | exact hb)]
             simp
    · change (∏ p ∈ T, (1-((roots N ![a,b'] p).card:ℝ)/((p:ℝ)-1))) = ∏ p ∈ T, (1-((if full then roots N ![a,b] p else roots N ![a] p).card:ℝ)/((p:ℝ)-1))
      apply Finset.prod_congr rfl; intro p hp
      cases full
      · simp [b',hh p (htp p hp) (dvd_prod_of_mem id hp)]
      · rfl


/-- The prime-root mass at the large cutoff fits the same Brun truncation
as the exponential remainder, uniformly in the CRT representative. -/
theorem pair_root_mass {ζ D : ℝ} (hζ : 0 < ζ) (hD : 0 < D) :
    ∃ T : ℝ, D+16 ≤ T ∧ ∀ᶠ L : ℝ in Filter.atTop,
    let z := Real.exp (L^ζ)
    ∀ (N : ℤ) (a : Fin 2 → ℕ) (P : ℕ),
      (∀ p ∈ P.primeFactors, (p:ℝ) ≤ z ∧ ¬(p:ℤ) ∣ N) →
      Real.exp 2*(∑ p ∈ P.primeFactors, ((roots N a p).card:ℝ)/((p:ℝ)-1)) ≤
        (⌈T*Real.log L⌉₊:ℝ)+1 := by
  obtain ⟨M,hM,hm⟩ := sum_prime_inv_pred_le
  let T := D+16+Real.exp 2*2*(ζ+M)
  refine ⟨T,le_add_of_nonneg_right (by positivity),?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1),
    (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hζ)).eventually (Filter.eventually_ge_atTop 2)] with L hL hz2
  intro z N a P hp
  have hL0 := (Real.exp_pos 1).trans_le hL
  have hl : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).mpr hL
  have hsub : P.primeFactors ⊆ (Icc 1 ⌊z⌋₊).filter Nat.Prime := fun p h =>
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).one_le,Nat.le_floor (hp p h).1⟩,Nat.prime_of_mem_primeFactors h⟩
  have h₁ : (∑ p ∈ P.primeFactors, ((roots N a p).card:ℝ)/((p:ℝ)-1)) ≤ 2*(Real.log (Real.log z)+M) := by
    calc _ ≤ ∑ p ∈ P.primeFactors, 2*(1/((p:ℝ)-1)) := by
            apply sum_le_sum; intro p h
            rw [mul_one_div]
            apply div_le_div_of_nonneg_right (by exact_mod_cast root_count_le (Nat.prime_of_mem_primeFactors h) N a (hp p h).2)
            exact sub_nonneg.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_le)
         _ ≤ _ := by
            rw [←mul_sum]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact (sum_le_sum_of_subset_of_nonneg hsub (fun p h _ => inv_pred_nonneg (mem_filter.mp h).2)).trans (hm z hz2)
  have he : Real.log (Real.log z) = ζ*Real.log L := by rw [show z=Real.exp (L^ζ) from rfl,Real.log_exp,Real.log_rpow hL0]
  have h₂ : Real.exp 2*(2*(Real.log (Real.log z)+M)) ≤ T*Real.log L := by
    rw [he]; dsimp [T]
    nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos 2).le hM) (sub_nonneg.mpr hl),
      mul_nonneg hD.le (by linarith : 0 ≤ Real.log L)]
  have hceil := Nat.le_ceil (T*Real.log L)
  exact (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos 2).le).trans (h₂.trans (by linarith))

theorem prime_product_abs_le_one {r : ℕ} (N : ℤ) (a : Fin r → ℕ) (P : ℕ) :
    |∏ p ∈ P.primeFactors, (1-((roots N a p).card:ℝ)/((p:ℝ)-1))| ≤ 1 := by
  rw [abs_prod]; apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hsub : roots N a p ⊆ (range p).filter (fun u => p.Coprime u) := by
    intro u h; simp only [roots,mem_filter] at h; exact mem_filter.mpr ⟨h.1,h.2.1.symm⟩
  have hc := card_le_card hsub
  rw [←Nat.totient_eq_card_coprime,Nat.totient_prime hpr] at hc
  have hh : ((roots N a p).card:ℝ) ≤ (p:ℝ)-1 := by
    have := (Nat.cast_le.mpr hc : ((roots N a p).card:ℝ) ≤ ((p-1:ℕ):ℝ))
    simpa only [Nat.cast_sub hpr.one_le,Nat.cast_one] using this
  have hden : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hpr.one_lt)
  have hlo := div_nonneg (Nat.cast_nonneg (α:=ℝ) (roots N a p).card) hden.le
  have hhi := (div_le_one hden).mpr hh
  rw [abs_le]; constructor <;> linarith

end KcShiftTuple
