import Conjectures.Oeis.A217785Goal4.Part007


/- RingCount -/
section
namespace SunPacket
open Finset
open scoped Classical
variable {A : Type} [Fintype A] {p b e a : ℕ} {v : A → ℕ}

omit [Fintype A] in
set_option maxRecDepth 4000 in
lemma boundary {S T : Finset A} (ht : T ⊆ S)
    (h : ∀ i ∈ S, e ≤ b*v i)
    (heq : b*(∑ i ∈ S, v i) = b*(∑ i ∈ T, v i)+(S.card-T.card)*e) :
    ∀ i ∈ S \ T, b*v i = e := by
  have hsum := sum_sdiff ht (f := v)
  have hs : ∑ i ∈ S \ T, b*v i = ∑ _ ∈ S \ T, e := by
    rw [← mul_sum,sum_const,smul_eq_mul,card_sdiff_of_subset ht]
    rw [← hsum,mul_add] at heq
    omega
  intro i hi
  apply le_antisymm _ (h _ (mem_sdiff.mp hi).1)
  by_contra! hh
  exact (sum_lt_sum (fun j hj => h j (mem_sdiff.mp hj).1) ⟨i,hi,hh⟩).ne hs.symm

set_option maxRecDepth 4000 in
lemma inside {i : A} (hv : 0 < v i) (h : (∑ i, v i) = a*e)
    (hs : (∑ i ∈ near b e v, v i) = a*e) : i ∈ near b e v := by
  by_contra hi
  have hc := sum_add_sum_compl (near b e v) v
  have hl := single_le_sum (f := v) (fun j _ => Nat.zero_le _) (mem_compl.mpr hi)
  omega

set_option maxRecDepth 4000 in
lemma annulus (hp : 2 ≤ p) (ha : 0 < a) (_he : 0 < e)
    (h : (∑ i, v i) = a*e)
    (hs : ∀ j < a, 0 < j ∨ 2 < p ∨ j+1 = a →
      (near (span p j) e v).card = p^(j+1) ∧
      ∑ i ∈ near (span p j) e v, v i = (j+1)*e)
    (i : A) (hi : 0 < v i) :
    ∃ j < a, ∃ T : Finset A, let S := near (span p j) e v
      T ⊆ S ∧ i ∈ S \ T ∧ (∀ k ∈ S \ T, span p j*v k = e) ∧
      (∀ k ∈ T, v i < v k) ∧ T.card*(p-1) ≤ span p j ∧
      (T.Nonempty → 1 < a) ∧
      ((S \ T).card = span p j ∨ (p = 2 ∧ 1 < a ∧ 2*v i = e ∧ T = ∅)) := by
  have hex : ∃ j < a, (0 < j ∨ 2 < p ∨ j+1 = a) ∧ i ∈ near (span p j) e v := by
    refine ⟨a-1,by omega,by omega,inside hi h ?_⟩
    simpa only [Nat.sub_add_cancel ha] using (hs (a-1) (by omega) (by omega)).2
  let j := Nat.find hex
  obtain ⟨hj,hj',hij⟩ : j < a ∧ (0 < j ∨ 2 < p ∨ j+1 = a) ∧
      i ∈ near (span p j) e v := Nat.find_spec hex
  let S := near (span p j) e v
  have hS (k) (hk : k ∈ S) : e ≤ span p j*v k := (mem_filter.mp hk).2
  obtain ⟨hc,hw⟩ := hs j hj hj'
  change S.card = _ at hc
  change (∑ i ∈ S, v i) = _ at hw
  refine ⟨j,hj,?_⟩
  by_cases hbot : j = 0 ∨ (p = 2 ∧ j = 1)
  · have heq : span p j*(∑ k ∈ S, v k) = span p j*(∑ k ∈ (∅ : Finset A), v k) +
        (S.card-(∅ : Finset A).card)*e := by
      rw [hw,hc]
      rcases hbot with hh|⟨hp,hh⟩
      · simp [span,hh]
      · simp [span,hh,hp];ring
    have hB := boundary (empty_subset S) hS heq
    have hi' : i ∈ S \ ∅ := by simpa using hij
    refine ⟨∅,empty_subset S,hi',hB,by simp,by simp,by simp,?_⟩
    rcases hbot with hj|⟨hp,hj0⟩
    · left; simp [S,hj,span] at hc ⊢; exact hc
    right
    exact ⟨hp,by omega,by simpa [span,hp,hj0] using hB i hi',rfl⟩
  let T := near (span p (j-1)) e v
  have hj0 : 0 < j := by omega
  have hj1 : j-1+1 = j := by omega
  have hh := strict hp (show 0 < j-1 ∨ 2 < p by omega)
  rw [hj1] at hh
  obtain ⟨hc',hw'⟩ := hs (j-1) (by omega) (by omega)
  rw [hj1] at hc' hw'
  change T.card = _ at hc'
  change (∑ k ∈ T, v k) = _ at hw'
  have ht : T ⊆ S := fun k hk => mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hk).2
    (Nat.mul_le_mul_right (v k) hh.le)⟩
  have hi' : i ∈ S \ T := mem_sdiff.mpr ⟨hij,fun hk =>
    Nat.find_min hex (show j-1 < j by omega) ⟨by omega,by omega,hk⟩⟩
  have hsp : span p j = p^j*(p-1) := if_neg hj0.ne'
  have hcT : S.card-T.card = span p j := by
    rw [hc,hc',hsp,pow_succ,Nat.mul_sub,mul_one]
  have hB := boundary ht hS (by rw [hw,hw',hcT]; ring)
  refine ⟨T,ht,hi',hB,?_,by rw [hc',hsp],fun _ => by omega,Or.inl ?_⟩
  · intro k hk
    by_contra! hki
    exact (mem_sdiff.mp hi').2 (mem_filter.mpr ⟨mem_univ _,
      le_trans (mem_filter.mp hk).2 (Nat.mul_le_mul_left _ hki)⟩)
  rw [card_sdiff_of_subset ht,hcT]
end SunPacket
end

/- Acute -/
section
namespace SunPacket
open NumberField SunNewton Finset
variable {R : Type} [CommRing R] {P : Ideal R} {x y z : R} {b d : ℕ}

set_option maxRecDepth 4000 in
lemma reverse (h : Exact P (x-y) b) : Exact P (y-x) b := by
  exact ⟨by simpa using (P^b).neg_mem h.1,fun hh => h.2 (by simpa using (P^(b+1)).neg_mem hh)⟩

set_option maxRecDepth 4000 in
lemma diff (h : Exact P (z-x) b) (h' : Exact P (z-y) d) (hlt : b < d) :
    Exact P (x-y) b := by
  simpa using (reverse h).add_hi (h'.lower hlt)

set_option maxRecDepth 4000 in
lemma trans {P : Ideal R} (h : x-y ∈ P) (hy : y-z ∈ P) : x-z ∈ P := by
  simpa using P.add_mem h hy

set_option maxRecDepth 4000 in
lemma nmem {P : Ideal R} (h : x-y ∈ P) (hy : y ∉ P) : x ∉ P :=
  fun hx => hy (by simpa using P.sub_mem hx h)
variable {L : Type} [Field L] [NumberField L] {p m w : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {c r : 𝓞 L}

set_option maxRecDepth 4000 in
lemma coordinate (hm : ¬p ∣ m) (hc : c ∉ Q) (h : c^m-1 ∈ Q^(w+1)) (hb : b ≤ w)
    (hr : Exact Q (c-r) b) (hr' : 0 < b) : Exact Q (r^m-1) b := by
  have hs := unit (SunLayer.slope hm hc (hr.pos.mp hr'))
  have hd := hs.mul hr (over_ne p Q)
  rw [zero_add,geom_sum₂_mul] at hd
  simpa using (reverse hd).add_hi (Ideal.pow_le_pow_right (Nat.succ_le_succ hb) h)

omit [NumberField L] in
set_option maxRecDepth 4000 in
lemma unique_zero {n : ℕ} {s : 𝓞 L}
    (hr : r ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*r - ((n+1 : ℕ) : 𝓞 L))
    (hs : s ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*s - ((n+1 : ℕ) : 𝓞 L))
    (h : r ∈ Q) (h' : s ∈ Q) : r = s := by
  by_contra hne
  have hh : ∑ k ∈ range (n+2), r^k*s^(n+2-1-k) = (((n+1:ℕ):𝓞 L)+1) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [geom_sum₂_mul,hr,hs]; ring
  have hm : (((n+1:ℕ):𝓞 L)+1) ∈ Q := by
    rw [← hh]
    apply Ideal.sum_mem
    intro k hk
    by_cases h0 : k = 0
    · exact Ideal.mul_mem_left _ _ (Q.pow_mem_of_mem h' _ (by omega))
    exact Ideal.mul_mem_right _ _ (Q.pow_mem_of_mem h _ (by omega))
  have ht := Q.sub_mem (Ideal.mul_mem_right r _ hm) (Q.pow_mem_of_mem h (n+2) (by omega))
  rw [hr,sub_sub_cancel] at ht
  have h1 := Q.sub_mem hm ht
  rw [add_sub_cancel_left] at h1
  exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
end SunPacket
end

/- Orient -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a b : ℕ} [hp : Fact p.Prime] [hqp : Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s T : Finset A} {x : A → 𝓞 L} {v : A → ℕ}

set_option maxRecDepth 4000 in
noncomputable def charge (Q : Ideal (𝓞 L)) (m : ℕ) (x : A → 𝓞 L) (i k : A) :=
  let u := ord Q (x i^m-1)
  let w := ord Q (x k^m-1)
  if w < u then 0 else if w = u then ord Q (x i-x k) else 2*ord Q (x i-x k)

include hp hqp in
set_option maxRecDepth 4000 in
lemma together (he : Q.ramificationIdx ℤ = e)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hv : ∀ k, 0 < v k → Exact Q (x k^m-1) (v k))
    (hclass : ∀ k, x i-x k ∈ Q → 0 < v k)
    (hi : 0 < v i) (hb : b*v i = e) (hc : (univ.filter (fun k => v k = v i)).card ≤ b)
    (hs : Stable L s) (his : i ∈ s) : ∀ k, v k = v i → k ∈ s := by
  let I := Q.inertia Gal(L/ℚ)
  let B := (orbit I i).toFinset
  have hx (σ : Gal(L/ℚ)) (k : A) : x (σ • k)^m-1 = σ • (x k^m-1) := by
    rw [hg,smul_sub,smul_one,smul_pow']
  have hd : e ∣ (orbit I i).ncard * v i := by
    rw [← he]
    exact orbit_order p Q (fun k => x k^m-1) hx i (hv i hi)
  let S := univ.filter (fun k => v k = v i)
  have hsub : B ⊆ S := by
    intro k hk
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
    have h1 : x i-x (σ • i) ∈ Q := by
      change x i-x (σ.val • i) ∈ Q
      rw [hg]
      simpa using Q.neg_mem (σ.prop (x i))
    refine mem_filter.mpr ⟨mem_univ _,(hv _ (hclass _ h1)).unique ?_⟩
    rw [show x (σ • i)^m-1 = σ.val • (x i^m-1) from hx _ _]
    exact exact_smul σ (hv i hi)
  have hl := Nat.le_of_dvd (Nat.mul_pos ((Set.ncard_pos (Set.toFinite _)).mpr (show
      (orbit I i).Nonempty from ⟨i,mem_orbit_self i⟩)) hi) hd
  have hec : B.card = (orbit I i).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have heq : B = S := eq_of_subset_of_card_le hsub (hc.trans (by
    rw [hec]; exact Nat.le_of_mul_le_mul_right (hb.le.trans hl) hi))
  intro k hk
  have hk' : k ∈ B := heq.symm ▸ (show k ∈ S from mem_filter.mpr ⟨mem_univ _,hk⟩)
  obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk'
  exact (hs σ.val i).mpr his

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] hp hQ [Q.LiesOver (Ideal.span {(p : ℤ)})] in
set_option maxRecDepth 4000 in
lemma ordinary {c : 𝓞 L} (hv : ∀ k, Exact Q (c-x k) (v k))
    (hf : ∀ k, 0 < v k → Exact Q (x k^m-1) (v k))
    (hi : 0 < v i) (hb : b*v i = e) (hs : ∀ k, v k = v i → k ∈ s)
    (ht : ∀ k, v i < v k → k ∈ T) (hc : T.card*(p-1) ≤ b) (ha : T.Nonempty → 1 < a) :
    (∑ k ∈ sᶜ, charge Q m x i k)*(p-1) ≤ 2*e ∧
    (a ≤ 1 → (∑ k ∈ sᶜ, charge Q m x i k) = 0) := by
  have hle : ∑ k ∈ sᶜ, charge Q m x i k ≤ ∑ _ ∈ T, 2*v i := by
    have h : ∀ k ∈ sᶜ, charge Q m x i k ≤ if k ∈ T then 2*v i else 0 := by
      intro k hk
      have hne : v k ≠ v i := mt (hs k) (mem_compl.mp hk)
      unfold charge
      dsimp only
      rw [(hf i hi).eq]
      rcases lt_or_gt_of_ne hne with hk'|hk'
      · rw [(reverse (diff (hv k) (hv i) hk')).eq]
        by_cases h0 : 0 < v k
        · rw [(hf k h0).eq,if_pos hk'];omega
        have hz : v k = 0 := by omega
        simp [hz]
      rw [(hf k (hi.trans hk')).eq,(diff (hv i) (hv k) hk').eq,if_pos (ht k hk'),
        if_neg hk'.not_gt,if_neg hne]
    refine (sum_le_sum h).trans ?_
    rw [← sum_filter]
    exact sum_le_sum_of_subset (fun k hk => (mem_filter.mp hk).2)
  rw [sum_const,smul_eq_mul] at hle
  constructor
  · apply (Nat.mul_le_mul_right _ hle).trans
    rw [show T.card*(2*v i)*(p-1) = 2*(T.card*(p-1)*v i) by ring,← hb]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
  intro h
  have hz := not_nonempty_iff_eq_empty.mp (mt ha h.not_gt)
  rw [hz,card_empty,zero_mul] at hle
  omega
end SunPacket
end

/- Central -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a n : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s : Finset A}

set_option maxRecDepth 4000 in
lemma central (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a) (ha0 : 0 < a)
    (he : Q.ramificationIdx ℤ = e) (he0 : 0 < e)
    (hs : Stable L s) (his : i ∈ s) (hi : 1-x i ∈ Q) :
    (∑ k ∈ sᶜ, charge Q m x i k)*(p-1) ≤ 2*e ∧
    (a ≤ 1 → (∑ k ∈ sᶜ, charge Q m x i k) = 0) := by
  let v := fun k => ord Q (1-x k)
  have hv (k) : Exact Q (1-x k) (v k) := exact_ord _ (sub_ne_zero.mpr (hu k).symm)
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hf (k) (hk : 0 < v k) : Exact Q (x k^m-1) (v k) :=
    coordinate hm h1 (w := v k) (by simp) le_rfl (hv k) hk
  have hp2 := hp.out.two_le
  have hpos := (hv i).pos.mpr hi
  have hr' (k) (hk : 0 < v k) := SunBinary.root_order ha0 he0 hp2 ha he (hr k) (hv k) hk
  obtain ⟨j,hj,hb⟩ := hr' i hpos
  have hc (r : ℕ) (hr' : r < a) : (near (width p r) e v).card + 2 = p^(r+1) := by
    have h := SunBinary.count_layers hp2 ha hd x hx hu hr hr' (near (width p r) e v)ᶜ
      (P := Q) (by simp [near,v,he])
    rw [card_compl,hd,Nat.sub_sub_self (hd ▸ card_le_univ _)] at h
    exact h
  let B := univ.filter (fun k => width p j*v k = e)
  have hB : B.card = width p j := SunBinary.level_count hp2 he0 v hr' hc hj
  have hsize : (univ.filter fun k => v k = v i).card ≤ width p j := by
    rw [← hB]
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hk).2,hb]⟩
  have hall := together (p := p) he hg hf (fun k hk => (hv k).pos.mpr (trans hi hk))
    hpos hb hsize hs his
  let T := near (width p j) e v \ B
  have hsub : B ⊆ near (width p j) e v :=
    fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.ge⟩
  have ht : T.card + width p j + 2 = p^(j+1) := by
    unfold T
    rw [card_sdiff_of_subset hsub]
    have := card_le_card hsub
    have := hc j hj
    omega
  refine ordinary (T := T) hv hf hpos hb hall ?_ ?_ ?_
  · intro k hk
    have ht : e < width p j*v k := by
      rw [← hb]
      exact Nat.mul_lt_mul_of_pos_left hk (Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at hb;omega))
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht.le⟩,
      fun h => ht.ne' (mem_filter.mp h).2⟩
  · by_cases hj0 : j = 0
    · simp [width,hj0] at ht
      rw [show T.card = 0 by omega,zero_mul];omega
    rw [width,if_neg hj0] at ht ⊢
    rw [pow_succ,Nat.mul_sub,mul_one] at ht
    exact Nat.mul_le_mul_right _ (by omega)
  intro h
  have := card_pos.mpr h
  by_contra! h'
  simp [width,show j = 0 by omega] at ht
  omega
end SunPacket
end

/- Quartet -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a n : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s : Finset A}

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
set_option maxRecDepth 4000 in
lemma derivative_sum (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization p = a) (he : Q.ramificationIdx ℤ = e)
    (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) :
    ∑ k ∈ univ.erase i, ord Q (x i-x k) = a*e := by
  have h0 := over_ne p Q
  have h := SunTower.exact_prod_on h0 (s := univ.erase i) (f := fun k => x i-x k)
    (g := fun k => ord Q (x i-x k)) (fun k hk =>
      exact_ord _ (sub_ne_zero.mpr (hx.ne (mem_erase.mp hk).1.symm)))
  have hh := ((unit hi).mul (reverse (unit hi')) h0).mul h h0
  rw [zero_add,zero_add,SunTower.identity hd x hx hu hr] at hh
  have ht := nat_exact (p := p) Q (show (n+2)*(n+1) ≠ 0 by positivity)
  rw [show n+2-1 = n+1 by omega] at ha
  rw [ha,he] at ht
  exact hh.unique ht

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] hQ in
set_option maxRecDepth 4000 in
lemma quartet {x : A → 𝓞 L} {v : A → ℕ} {c : 𝓞 L} {S : Finset A}
    (hv : ∀ k, Exact Q (c-x k) (v k))
    (hf : ∀ k, 0 < v k → Exact Q (x k^m-1) (v k))
    (hi : 0 < v i) (his : i ∈ s) (hiS : i ∈ S)
    (hS : ∀ k, k ∈ S ↔ v i ≤ v k) (hSame : ∀ k ∈ S, v k = v i)
    (hsum : (∑ k, v k) = a*e) (hin : (∑ k ∈ S, v k) = 2*e)
    (hd : ∑ k ∈ univ.erase i, ord Q (x i-x k) = a*e) :
    (∑ k ∈ sᶜ, charge Q m x i k) ≤ 2*e := by
  let D := fun k => ord Q (x i-x k)
  have hout (k) (hk : k ∉ S) : D k = v k ∧ charge Q m x i k = 0 := by
    have hk' := lt_of_not_ge (mt (hS k).mpr hk)
    have he := (reverse (diff (hv k) (hv i) hk')).eq
    refine ⟨he,?_⟩
    unfold charge
    dsimp only
    rw [he,(hf i hi).eq]
    by_cases h : 0 < v k
    · rw [(hf k h).eq,if_pos hk']
    simp [show v k = 0 by omega]
  have heq : (∑ k ∈ Sᶜ, D k) = ∑ k ∈ Sᶜ, v k := sum_congr rfl
    (fun k hk => (hout k (mem_compl.mp hk)).1)
  have hs := sum_add_sum_compl S v
  rw [hsum,hin,← heq] at hs
  have ht : Sᶜ ⊆ univ.erase i := fun k hk =>
    mem_erase.mpr ⟨fun h => mem_compl.mp hk (h.symm ▸ hiS),mem_univ _⟩
  have hh := sum_sdiff ht (f := D)
  have hle : (∑ k ∈ sᶜ, charge Q m x i k) ≤ ∑ k ∈ univ.erase i \ Sᶜ, D k := by
    rw [← sum_filter_of_ne (p := fun k => k ∈ S)
      (fun k _ hk => by_contra fun h => hk (hout k h).2)]
    apply le_trans _ (sum_le_sum_of_subset (show (sᶜ.filter fun k => k ∈ S) ⊆ univ.erase i \ Sᶜ from ?_))
    · apply sum_le_sum
      intro k hk
      have h := hSame k (mem_filter.mp hk).2
      simp [charge,D,(hf i hi).eq,(hf k (h.symm ▸ hi)).eq,h]
    intro k hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hk
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => mem_compl.mp h1 (h.symm ▸ his),
      mem_univ _⟩,fun h => mem_compl.mp h h2⟩
  change (∑ k ∈ univ.erase i, D k) = _ at hd
  omega
end SunPacket
end

/- Peripheral -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a n : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s : Finset A}

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4000 in
lemma peripheral (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a) (ha0 : 0 < a)
    (he : Q.ramificationIdx ℤ = e) (he0 : 0 < e)
    (hs : Stable L s) (his : i ∈ s) (hN : n+1 = p^a*m ∨ n+2 = p^a*m) (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) :
    (∑ k ∈ sᶜ, charge Q m x i k)*(p-1) ≤ 2*e ∧
    (a ≤ 1 → (∑ k ∈ sᶜ, charge Q m x i k) = 0) := by
  have hh := SunFull.high_value hN (hr i) hi
  rw [he] at hh
  obtain ⟨c,hci,ht⟩ := lift_center hm ha0 he0 hh
  have hc : c ∉ Q := nmem hci hi
  have hc1 : 1-c ∉ Q := fun h => hi' (trans h hci)
  obtain ⟨v,hv,hsum,hcount⟩ := shells hd x hx hu hr hm ha he he0 hN hc1 hc ht
  have hf (k) (hk : 0 < v k) : Exact Q (x k^m-1) (v k) :=
    coordinate hm hc ht ((single_le_sum (f := v) (fun k _ => Nat.zero_le _) (mem_univ k)).trans_eq
      hsum) (hv k) hk
  have hpos := (hv i).pos.mpr hci
  obtain ⟨j,hj,T,hsub,hij,hb,hT,hcT,haT,hdich⟩ := annulus hp.out.two_le ha0 he0 hsum hcount i hpos
  let S := near (span p j) e v
  have heq := hb i hij
  have hsp := span_pos hp.out.two_le j
  have hS (k) : k ∈ S ↔ v i ≤ v k := by
    simp only [S,near,mem_filter,mem_univ,true_and]
    rw [← heq, Nat.mul_le_mul_left_iff hsp]
  rcases hdich with hsiz | ⟨hp2,ha2,h2,hT0⟩
  · have hsize : (univ.filter (fun k => v k = v i)).card ≤ span p j := by
      rw [← hsiz]
      apply card_le_card
      intro k hk
      have hk' := (mem_filter.mp hk).2
      exact mem_sdiff.mpr ⟨(hS k).mpr hk'.ge,fun h => (hT k h).ne hk'.symm⟩
    have hall := together (p := p) he hg hf (fun k hk => (hv k).pos.mpr (trans hci hk))
      hpos heq hsize hs his
    refine ordinary hv hf hpos heq hall ?_ hcT haT
    intro k hk
    by_contra h
    have h' := hb k (mem_sdiff.mpr ⟨(hS k).mpr hk.le,h⟩)
    exact (Nat.mul_lt_mul_of_pos_left hk hsp).ne (heq.trans h'.symm)
  have hss : S = near (span p 1) e v := by
    have he' : span p j = span p 1 := by
      rw [show span p 1 = 2 by simp [span,hp2]]
      exact Nat.eq_of_mul_eq_mul_right hpos (heq.trans h2.symm)
    unfold S
    rw [he']
  have hin : ∑ k ∈ S, v k = 2*e := by
    rw [hss]
    exact (hcount 1 ha2 (by omega)).2
  have hsame (k) (hk : k ∈ S) : v k = v i :=
    Nat.eq_of_mul_eq_mul_left hsp ((hb k (mem_sdiff.mpr ⟨hk,by rw [hT0];simp⟩)).trans heq.symm)
  have hq := quartet hv hf hpos his (mem_sdiff.mp hij).1 hS hsame hsum hin
    (derivative_sum hd x hx hu hr ha he hi hi')
  exact ⟨by simpa [hp2] using hq,fun h => (ha2.not_ge h).elim⟩
end SunPacket
end

/- SumCut -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a n : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s : Finset A}

set_option maxRecDepth 4000 in
lemma row (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a) (ha0 : 0 < a)
    (he : Q.ramificationIdx ℤ = e) (he0 : 0 < e)
    (hs : Stable L s) (his : i ∈ s) (hN : n+1 = p^a*m ∨ n+2 = p^a*m) :
    (∑ k ∈ sᶜ, charge Q m x i k)*(p-1) ≤ 2*e ∧
    (a ≤ 1 → (∑ k ∈ sᶜ, charge Q m x i k) = 0) := by
  by_cases hi : x i ∈ Q
  · have hz : ∑ k ∈ sᶜ, charge Q m x i k = 0 := by
      apply sum_eq_zero
      intro k hk
      have h : x i-x k ∉ Q := by
        intro h
        have h' : x k ∈ Q := by simpa using Q.sub_mem hi h
        exact mem_compl.mp hk ((hx (unique_zero (hr i) (hr k) hi h')) ▸ his)
      simp [charge,(unit h).eq]
    simp [hz]
  by_cases hi' : 1-x i ∈ Q
  · exact central hd x hx hu hg hr hm ha ha0 he he0 hs his hi'
  exact peripheral hd x hx hu hg hr hm ha ha0 he he0 hs his hN hi hi'

omit [Fintype A] [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] hQ hp in
set_option maxRecDepth 4000 in
lemma pair {x : A → 𝓞 L} (hx : Function.Injective x) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (m : ℕ) (i k : A) (h : i ≠ k) :
    charge Q m x i k + charge Q m x k i = 2*ord Q (x i-x k) := by
  have hh := exact_ord Q (sub_ne_zero.mpr (hx.ne h))
  unfold charge
  dsimp only
  rw [(reverse hh).eq]
  split_ifs <;> omega

set_option maxRecDepth 4000 in
lemma sum_cut (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a) (ha0 : 0 < a)
    (he : Q.ramificationIdx ℤ = e) (he0 : 0 < e) (hs : Stable L s)
    (hN : n+1 = p^a*m ∨ n+2 = p^a*m) :
    let D := ∑ i ∈ s, ∑ k ∈ sᶜ, ord Q (x i-x k)
    D*(p-1) ≤ n*e ∧ (a ≤ 1 → D = 0) := by
  let f := charge Q m x
  let D := ∑ i ∈ s, ∑ k ∈ sᶜ, ord Q (x i-x k)
  let C := fun t : Finset A => ∑ i ∈ t, ∑ k ∈ tᶜ, f i k
  have hC (t : Finset A) (ht : Stable L t) :
      C t*(p-1) ≤ t.card*(2*e) ∧ (a ≤ 1 → C t = 0) := by
    have h (i) (hi : i ∈ t) := row hd x hx hu hg hr hm ha ha0 he he0 ht hi hN
    unfold C
    constructor
    · rw [sum_mul,← smul_eq_mul,← sum_const]
      exact sum_le_sum (fun i hi => (h i hi).1)
    intro h'
    exact sum_eq_zero (fun i hi => (h i hi).2 h')
  have heq : C s + C sᶜ = 2*D := by
    unfold C D
    rw [compl_compl, sum_comm (s := sᶜ),← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl (fun k hk => pair hx Q m i k (fun h => mem_compl.mp hk (h ▸ hi)))
  obtain ⟨h1,h1'⟩ := hC s hs
  obtain ⟨h2,h2'⟩ := hC sᶜ hs.compl
  constructor
  · have h := Nat.add_le_add h1 h2
    rw [← add_mul,heq,← add_mul,card_add_card_compl,hd] at h
    change D * _ ≤ _
    nlinarith
  intro h
  rw [h1' h,h2' h] at heq
  change D = 0
  omega
end SunPacket
end

/- Complete -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset
open scoped Classical

set_option maxRecDepth 4000 in
lemma decompose {p a n : ℕ} (hp : p.Prime) (ha : ((n+2)*(n+2-1)).factorization p = a) :
    ∃ m, ¬p ∣ m ∧ (n+1 = p^a*m ∨ n+2 = p^a*m) := by
  have h : ∃ m, n+1 = p^a*m ∨ n+2 = p^a*m := by
    rcases split_pow hp (by omega : 2 ≤ n+2) ha.ge with ⟨m,hm⟩|⟨m,hm⟩
    · exact ⟨m,Or.inr hm⟩
    exact ⟨m,Or.inl (by omega)⟩
  obtain ⟨m,hm⟩ := h
  refine ⟨m,?_,hm⟩
  intro h
  have ht : p^(a+1) ∣ (n+2)*(n+2-1) := by
    rw [pow_succ,show n+2-1=n+1 by omega]
    have hd := mul_dvd_mul_left (p^a) h
    rcases hm with hh|hh
    · exact dvd_mul_of_dvd_right (hh.symm ▸ hd) _
    exact dvd_mul_of_dvd_left (hh.symm ▸ hd) _
  have h' := (hp.pow_dvd_iff_le_factorization (by exact Nat.mul_ne_zero (by omega) (by omega))).mp ht
  omega
variable {A L : Type} [Fintype A] [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]

set_option maxRecDepth 4000 in
lemma exact_cut {x : A → 𝓞 L} (hx : Function.Injective x) (s : Finset A)
    {z : ℤ} (hz : cross x s = (z:𝓞 L)) (hz0 : z.natAbs ≠ 0) :
    Exact Q (cross x s) (z.natAbs.factorization p*Q.ramificationIdx ℤ) ∧
    (∑ i ∈ s, ∑ k ∈ sᶜ, ord Q (x i-x k)) = z.natAbs.factorization p*Q.ramificationIdx ℤ := by
  have hh : Exact Q (cross x s) (z.natAbs.factorization p*Q.ramificationIdx ℤ) := by
    have hn := nat_exact (p := p) Q hz0
    rw [hz]
    rcases Int.natAbs_eq z with h|h
    · exact (show (z:𝓞 L) = (z.natAbs:𝓞 L) by simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun t : ℤ => (t:𝓞 L)) h).symm ▸ hn
    have h' : (z:𝓞 L) = -(z.natAbs:𝓞 L) := by simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun t : ℤ => (t:𝓞 L)) h
    rw [h']
    exact ⟨(Q^_).neg_mem hn.1,fun ht => hn.2 (by simpa using (Q^_).neg_mem ht)⟩
  refine ⟨hh,Exact.unique ?_ hh⟩
  have h0 := over_ne p Q
  apply SunTower.exact_prod_on h0
  intro i hi
  apply SunTower.exact_prod_on h0
  intro k hk
  exact exact_ord Q (sub_ne_zero.mpr (hx.ne (fun h => mem_compl.mp hk (h ▸ hi))))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
theorem local_estimate : Local := by
  intro n I L _ _ _ _ _ hd x hx hu hg hr s hs z hz p hp
  obtain ⟨hp,hpz,hz0⟩ := Nat.mem_primeFactors.mp hp
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let a := ((n+2)*(n+2-1)).factorization p
  let e := Q.ramificationIdx ℤ
  have he0 : 0 < e := Q.ramificationIdx_pos ℤ
  have hv : 0 < z.natAbs.factorization p := (hp.pow_dvd_iff_le_factorization hz0).mp
    (by simpa using hpz : p^1 ∣ z.natAbs)
  obtain ⟨hQz,hD⟩ := exact_cut (p := p) (Q := Q) hx s hz hz0
  have hpos := Nat.mul_pos hv he0
  have ha0 : 0 < a := by
    obtain ⟨i,hi,hh⟩ := Ideal.IsPrime.prod_mem_iff.mp (show (∏ i ∈ s, ∏ k ∈ sᶜ, (x i-x k)) ∈ Q from
      hQz.pos.mp hpos)
    obtain ⟨k,hk,hik⟩ := Ideal.IsPrime.prod_mem_iff.mp hh
    have hne : k ≠ i := fun h => mem_compl.mp hk (h.symm ▸ hi)
    have hm : (((n+2)*(n+1):ℕ):𝓞 L) ∈ Q := by
      rw [← SunTower.identity hd x hx hu hr i]
      apply Ideal.mul_mem_left
      exact Ideal.IsPrime.prod_mem_iff.mpr ⟨k,mem_erase.mpr ⟨hne,mem_univ _⟩,hik⟩
    have hp' := (under_nat (p := p) Q).mp hm
    apply (hp.pow_dvd_iff_le_factorization (by exact Nat.mul_ne_zero (by omega) (by omega))).mp
    simpa using hp'
  obtain ⟨m,hm,hN⟩ := decompose (n := n) hp (a := a) rfl
  obtain ⟨hcut,hzero⟩ := sum_cut hd x hx hu hg hr hm (a := a) rfl ha0 (Q := Q) rfl he0 hs hN
  rw [hD,mul_right_comm] at hcut
  rw [hD] at hzero
  have ha : 2 ≤ a := by_contradiction fun h => hpos.ne' (hzero (by omega))
  rw [mul_comm (n+1)]
  exact ⟨(hp.pow_dvd_iff_le_factorization (by positivity)).mpr ha,
    (Nat.le_of_mul_le_mul_right hcut he0).trans (Nat.le_succ n)⟩
end SunPacket
end

/- Filter -/
section
namespace SunGap
open Polynomial OeisA217785

set_option maxRecDepth 4000 in
def pm (a e u : ℕ) : Bool := (a^e) % u == 1 || (a^e) % u == u-1

set_option maxRecDepth 4000 in
lemma pm_of {a e u : ℕ} (hu : 1 < u)
    (h : (a:ZMod u)^e = 1 ∨ (a:ZMod u)^e = (-1)^e) : pm a e u = true := by
  let : Fact (1 < u) := ⟨hu⟩
  have h' : (a:ZMod u)^e = 1 ∨ (a:ZMod u)^e = -1 := by
    rcases h with h|h
    · exact Or.inl h
    rcases Nat.even_or_odd e with he|he
    · exact Or.inl (h.trans he.neg_one_pow)
    exact Or.inr (h.trans he.neg_one_pow)
  simp only [pm,Bool.or_eq_true,beq_iff_eq]
  rw [← ZMod.val_natCast, Nat.cast_pow]
  rcases h' with h|h
  · exact Or.inl (h ▸ ZMod.val_one u)
  right
  rw [h]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  exact ZMod.val_neg_one v

set_option maxRecDepth 4000 in
def valid (a b : ℕ) : Bool :=
  pm a (a*b) b && pm b (a*b) a && pm a (a*b+1) (a*b+1) && pm b (a*b+1) (a*b+1)
    && decide (40 * (rad b * rad (a*b+1)) ≤ (15*a+132)*a)

set_option maxRecDepth 4000 in
def casesFrom (lo count : ℕ) : List (ℕ × ℕ) :=
  (List.range' lo count).flatMap fun a =>
    ((List.range' a (10000/a+1-a)).filter (valid a)).map (fun b => (a,b))

set_option maxRecDepth 4000 in
lemma found {A B : ℕ} (ha : 3 ≤ A) (hab : A ≤ B) (h : A*B ≤ 10000)
    (hv : valid A B = true) : (A,B) ∈ casesFrom 3 98 := by
  have hA := Nat.mul_le_mul_left A hab
  have hu : A ≤ 100 := by nlinarith
  have hd : B ≤ 10000/A := by rw [Nat.le_div_iff_mul_le (by omega),mul_comm];exact h
  apply List.mem_flatMap.mpr
  exact ⟨A,List.mem_range'.mpr ⟨A-3,by omega,by omega⟩,List.mem_map.mpr ⟨B,List.mem_filter.mpr
    ⟨List.mem_range'.mpr ⟨B-A,by omega,by omega⟩,hv⟩,rfl⟩⟩
end SunGap
end

/- Census -/
section
namespace SunGap

set_option maxRecDepth 4000 in
lemma append_cases (s m n : ℕ) :
    casesFrom s (m+n) = casesFrom s m ++ casesFrom (s+m) n := by
  unfold casesFrom
  rw [← List.range'_append_1,List.flatMap_append]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part0 : casesFrom 3 1 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part1 : casesFrom 4 2 = [(5, 16)] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part2 : casesFrom 6 3 = [(7, 9)] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part3 : casesFrom 9 5 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part4 : casesFrom 14 8 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part5 : casesFrom 22 13 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part6 : casesFrom 35 20 = [(41, 160)] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part7 : casesFrom 55 27 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part8 : casesFrom 82 19 = [] := by decide +kernel

set_option maxRecDepth 4000 in
lemma census : casesFrom 3 98 = [(5,16),(7,9),(41,160)] := by
  rw [show 98 = 1+97 by decide,append_cases,part0,show 3+1 = 4 by decide]
  rw [show 97 = 2+95 by decide,append_cases,part1,show 4+2 = 6 by decide]
  rw [show 95 = 3+92 by decide,append_cases,part2,show 6+3 = 9 by decide]
  rw [show 92 = 5+87 by decide,append_cases,part3,show 9+5 = 14 by decide]
  rw [show 87 = 8+79 by decide,append_cases,part4,show 14+8 = 22 by decide]
  rw [show 79 = 13+66 by decide,append_cases,part5,show 22+13 = 35 by decide]
  rw [show 66 = 20+46 by decide,append_cases,part6,show 35+20 = 55 by decide]
  rw [show 46 = 27+19 by decide,append_cases,part7,show 55+27 = 82 by decide]
  rw [part8]
  rfl
end SunGap
end

/- Remaining -/
section
namespace SunGap
open Polynomial OeisA217785 SunResultantProof Real

set_option maxRecDepth 4000 in
lemma test_pair {n : ℕ} {a b : ℤ[X]} (hn : 1 ≤ n)
    (hab : polyS n = a*b) (ha : 0 < a.natDegree) (hb : 0 < b.natDegree) :
    3 ≤ a.leadingCoeff.natAbs ∧ a.leadingCoeff.natAbs * b.leadingCoeff.natAbs = n+1 ∧
      valid a.leadingCoeff.natAbs b.leadingCoeff.natAbs = true := by
  obtain ⟨ha',hb',hAB,hc,h⟩ := constraints n a b hab ha hb
  obtain ⟨hd,hpos,_,hl⟩ := SunTrace.necessary hn hab ha' hb' hAB hc
  let A := a.leadingCoeff.natAbs
  let B := b.leadingCoeff.natAbs
  have hr : ((rad B * rad (n+2) : ℕ) : ℝ) ≤ 3*A*log A :=
    le_trans (by exact_mod_cast Nat.le_of_dvd hpos hd) hl
  have h8 : log 8 < 2.1 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have ht : log A ≤ (A:ℝ)/8+1.1 := by
    have hp : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A from lt_of_lt_of_le (by decide) ha')
    linarith [tangent hp (by norm_num : (0:ℝ) < 8)]
  have hv : 40 * (rad B * rad (n+2)) ≤ (15*A+132)*A := by
    have hr' := hr.trans (mul_le_mul_of_nonneg_left ht (by positivity))
    have hl' : (40:ℝ)*(rad B* (rad (n+2):ℝ)) ≤ (15*A+132)*A := by
      push_cast at hr'
      linarith
    exact_mod_cast hl'
  have hc2 : (n+1).Coprime (n+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hdA : A ∣ n+1 := ⟨B,hAB.symm⟩
  have hdB : B ∣ n+1 := ⟨A,hAB.symm.trans (mul_comm ..)⟩
  refine ⟨ha',hAB,?_⟩
  unfold valid
  rw [hAB]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨pm_of (by omega) (h A (n+1) B (Or.inl rfl) (Or.inl rfl) hdB hc),
    pm_of (by omega) (h B (n+1) A (Or.inr rfl) (Or.inl rfl) hdA hc.symm)⟩,
    pm_of (by omega) (h A (n+2) (n+2) (Or.inl rfl) (Or.inr rfl) (dvd_refl _) (hc2.of_dvd_left hdA))⟩,
    pm_of (by omega) (h B (n+2) (n+2) (Or.inr rfl) (Or.inr rfl) (dvd_refl _) (hc2.of_dvd_left hdB))⟩,hv⟩

set_option maxRecDepth 4000 in
lemma small_data {n : ℕ} (hn : 1 ≤ n) (hle : n+1 ≤ 10000)
    (hi : ¬ Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    ∃ A B d e : ℕ, (A,B) ∈ casesFrom 3 98 ∧ A*B = n+1 ∧ d+e=n ∧
      (n+1)^d < A^(n+2) ∧ (n+1)^e < B^(n+2) ∧
      (∀ p : ℕ, p.Prime → (p ∣ n+1 ∨ p ∣ n+2) → ¬p ∣ A → p ∣ d ∨ p ∣ d+2) ∧
      (∀ p : ℕ, p.Prime → (p ∣ n+1 ∨ p ∣ n+2) → ¬p ∣ B → p ∣ e ∨ p ∣ e+2) := by
  obtain ⟨a,b,hab,ha,hdeg⟩ := SunShift.factor_pair hn hi
  obtain ⟨a,b,hab,ha,hb,hle'⟩ : ∃ a b : ℤ[X], polyS n = a*b ∧ 0 < a.natDegree ∧
      0 < b.natDegree ∧ a.leadingCoeff.natAbs ≤ b.leadingCoeff.natAbs := by
    rcases le_total a.leadingCoeff.natAbs b.leadingCoeff.natAbs with h|h
    · exact ⟨a,b,hab,ha,ha.trans_le hdeg,h⟩
    exact ⟨b,a,hab.trans (mul_comm ..),ha.trans_le hdeg,ha,h⟩
  obtain ⟨hA,hAB,ht⟩ := test_pair hn hab ha hb
  have hd := sunDegree n
  have h0 (u : ℤ[X]) (hu : 0 < u.natDegree) : u ≠ 0 := fun h => by simp [h] at hu
  rw [hab,natDegree_mul (h0 a ha) (h0 b hb)] at hd
  have ad : a ∣ polyS n := ⟨b,hab⟩
  have bd : b ∣ polyS n := ⟨a,hab.trans (mul_comm ..)⟩
  exact ⟨_,_,_,_,found hA hle' (hAB.trans_le hle) ht,hAB,hd,
    SunWindow.lower ad ha,SunWindow.lower bd hb,fun _ => SunWindow.residue ad,fun _ => SunWindow.residue bd⟩
end SunGap
end

/- FiniteGap -/
section
namespace SunGap
open Polynomial OeisA217785

set_option maxRecDepth 4000 in
lemma cap {n d A b : ℕ} (h : (n+1)^d < A^(n+2)) (hb : A^(n+2) ≤ (n+1)^b) : d < b :=
  lt_of_not_ge fun hd => h.not_ge (hb.trans (Nat.pow_le_pow_right (by omega) hd))

set_option maxRecDepth 4000 in
theorem small {n : ℕ} (hn : 1 ≤ n) (hle : n+1 ≤ 10000) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  by_contra hi
  obtain ⟨A,B,d,e,h,hN,hd,hA,hB,ha,hb⟩ := small_data hn hle hi
  rw [census] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have : n = 79 := by omega
    rw [this] at hd hA hB ha hb
    have hd' := cap (b := 30) hA (by decide +kernel)
    have he' := cap (b := 52) hB (by decide +kernel)
    have h1 := ha 2 (by decide) (by decide) (by decide)
    have h2 := hb 5 (by decide) (by decide) (by decide)
    omega
  · have : n = 62 := by omega
    rw [this] at hd hA hB ha hb
    have hd' := cap (b := 31) hA (by decide +kernel)
    have he' := cap (b := 34) hB (by decide +kernel)
    have h1 := ha 2 (by decide) (by decide) (by decide)
    have h2 := hb 7 (by decide) (by decide) (by decide)
    omega
  have : n = 6559 := by omega
  rw [this] at hd hA hB ha hb
  have hd' := cap (b := 2773) hA (by decide +kernel)
  have he' := cap (b := 3789) hB (by decide +kernel)
  have h2 := hb 41 (by decide) (by decide) (by decide)
  omega

set_option maxRecDepth 4000 in
theorem irreducible {n : ℕ} (hn : 1 ≤ n) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  rcases le_total (n+1) 10000 with h|h
  · exact small hn h
  exact exclude SunPacket.local_estimate h
end SunGap
end

/- SunAdditional -/
section
namespace SunMirror
open Polynomial OeisA217785 SunFamilies SunPower

set_option maxRecDepth 4000 in
theorem rational {n : ℕ} (hn : 1 ≤ n) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) :=
  SunGap.irreducible hn
end SunMirror
namespace SunMirror
open SunDensity SunFamilies Polynomial OeisA217785 Finset
open scoped Classical
variable {n X u : ℕ}
end SunMirror
namespace SunMirror
open SunDensity Finset
end SunMirror
namespace SunMirror
open Polynomial OeisA217785 SunFamilies SunPower SunDensity
variable {n p m : ℕ}
end SunMirror
namespace SunMirror
open SunDensity SunFamilies Finset
open scoped Classical
variable {n p m X u v z : ℕ}
end SunMirror
namespace SunMirror
open SunDensity SunFamilies Finset
open scoped Classical
variable {n p m X u v z : ℕ}
end SunMirror
namespace SunMirror
open SunDensity SunFamilies Finset
open scoped Classical
variable {n p m X u v z : ℕ}
end SunMirror
namespace SunMirror
open Polynomial OeisA217785 SunFamilies SunPower SunDensity Finset
open scoped Classical
variable {n p X : ℕ}

set_option maxRecDepth 4000 in
theorem odd (ho : Odd n) : {q | Witness n q}.Infinite :=
  SunFull.odd_many ho (rational (by obtain ⟨a,ha⟩ := ho;omega))

set_option maxRecDepth 4000 in
theorem any_many (hp : p.Prime) (h3 : 3 < p) (hd : p ∣ n+2) (he : Nonexceptional n) :
    {q | Witness n q}.Infinite :=
  SunFull.conditional hp h3 hd (rational (by have := Nat.le_of_dvd (by omega : 0 < n+2) hd;omega)) he

set_option maxRecDepth 4000 in
lemma smooth (hn : 1 ≤ n) (hx : Nonexceptional n) (hh : ¬Good n) :
    ∃ a b : ℕ, 0 < a ∧ n+2 = 2^a*3^b := by
  let a := (n+2).factorization 2
  let m := (n+2)/2^a
  have hm : ¬2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega : n+2 ≠ 0)
  have he : n+2 = 2^a*m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have he' : 2 ∣ n+2 := by
    by_contra h
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    exact hh ⟨rational hn,odd ho⟩
  have ha : 0 < a := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : n+2 ≠ 0)).mp he'
  refine ⟨a,m.primeFactorsList.length,ha,?_⟩
  have h : m = 3^m.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by intro h;rw [h,mul_zero] at he;omega)
    intro q hq hd
    have := hq.two_le
    have hq2 : q ≠ 2 := by rintro rfl; contradiction
    by_contra h
    exact hh ⟨rational hn,any_many hq (by omega) (he ▸ dvd_mul_of_dvd_right hd _) hx⟩
  rw [he,← h]
end SunMirror
namespace SunMirror
open Polynomial OeisA217785 SunFamilies SunPower SunDensity Finset
open scoped Classical
variable {n X : ℕ}

set_option maxRecDepth 4000 in
theorem composite_many (hn : 1 ≤ n) (hc : ¬(n+1).Prime) (he : Nonexceptional n) :
    {q | Witness n q}.Infinite :=
  SunFull.composite hn hc (rational hn) he

set_option maxRecDepth 4000 in
theorem remaining (hn : 1 ≤ n) (hx : Nonexceptional n) (hh : ¬ {q | Witness n q}.Infinite) :
    Even n ∧ (n+1).Prime ∧ ∃ a b : ℕ, 0 < a ∧ n+2 = 2^a*3^b := by
  refine ⟨?_,?_,smooth hn hx (fun h => hh h.2)⟩
  · exact n.even_or_odd.resolve_right (fun ho => hh (odd ho))
  exact of_not_not (fun hc => hh (composite_many hn hc hx))
end SunMirror
namespace SunMirror
open SunFamilies SunJones Polynomial OeisA217785
end SunMirror
end

/- SunRemainder -/
section
namespace SunMirror
open Polynomial OeisA217785 SunFamilies
variable {n a b : ℕ}

set_option maxRecDepth 4000 in
theorem four_many (hn : 1 ≤ n) (h4 : 4 ∣ n) (hx : Nonexceptional n) :
    {q | Witness n q}.Infinite := by
  by_cases hp : (n+1).Prime
  · exact SunPair.prime_many hn h4 hp hx
  exact composite_many hn hp hx

set_option maxRecDepth 4000 in
theorem exponents (hp : (n+1).Prime) (ha : 2 ≤ a) (he : n+2 = 2^a*3^b) :
    (b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b) := by
  have h : (2^a*3^b-1).Prime := by rw [← he,show n+2-1=n+1 by omega];exact hp
  by_cases hb : b = 0
  · rw [hb,pow_zero,mul_one] at h
    exact Or.inl ⟨hb,(Nat.prime_of_pow_sub_one_prime (by omega) h).2⟩
  refine Or.inr ⟨by omega,?_⟩
  let d := a.gcd b
  change d = 1
  by_contra hd
  obtain ⟨i,hi⟩ := (show d ∣ a from Nat.gcd_dvd_left a b)
  obtain ⟨j,hj⟩ := (show d ∣ b from Nat.gcd_dvd_right a b)
  have h' : ((2^i*3^j)^d-1).Prime := by
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm i,mul_comm j,← hi,← hj];exact h
  have he' := (Nat.prime_of_pow_sub_one_prime hd h').1
  have hj' : j ≠ 0 := fun hz => hb (by rw [hj,hz,mul_zero])
  have h3 := Nat.le_self_pow hj' 3
  have hle := Nat.le_mul_of_pos_left (3^j) (by positivity : 0 < 2^i)
  omega

set_option maxRecDepth 4000 in
theorem sharp (hn : 1 ≤ n) (hx : Nonexceptional n) (h : ¬ {q | Witness n q}.Infinite) :
    n % 4 = 2 ∧ (n+1).Prime ∧ ∃ a b : ℕ, 2 ≤ a ∧ n+2 = 2^a*3^b ∧
      ((b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b)) := by
  obtain ⟨he,hp,a,b,ha,hab⟩ := remaining hn hx h
  have hd : ¬4 ∣ n := fun h4 => h (four_many hn h4 hx)
  have hv : n % 4 = 2 := by rw [even_iff_two_dvd] at he;omega
  have ha' : 2 ≤ a := by
    by_contra! h'
    rw [show a=1 by omega,pow_one] at hab
    have ho : Odd (3^b) := (by decide : Odd 3).pow
    obtain ⟨i,hi⟩ := ho
    omega
  exact ⟨hv,hp,a,b,ha',hab,exponents hp ha' hab⟩
end SunMirror
namespace SunMirror
open Polynomial OeisA217785 SunFamilies
variable {n a b : ℕ}

set_option maxRecDepth 4000 in
theorem two (h8 : n % 8 = 2) : {p | Witness n p}.Infinite :=
  SunQuart.infinite h8 (rational (by omega))

set_option maxRecDepth 4000 in
theorem last_family (hn : 1 ≤ n) (hx : Nonexceptional n) (h : ¬ {q | Witness n q}.Infinite) :
    n % 8 = 6 ∧ (n+1).Prime ∧ ∃ a b : ℕ, 3 ≤ a ∧ n+2 = 2^a*3^b ∧
      ((b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b)) := by
  obtain ⟨he,hp,a,b,ha,hab,hc⟩ := sharp hn hx h
  have h2 : n % 8 ≠ 2 := fun he' => h (two he')
  have ha' : 3 ≤ a := by
    by_contra! h'
    rw [show a=2 by omega] at hab
    have ho : Odd (3^b) := (by decide : Odd 3).pow
    obtain ⟨i,hi⟩ := ho
    omega
  exact ⟨by omega,hp,a,b,ha',hab,hc⟩

set_option maxRecDepth 4000 in
def LastCycles : Prop :=
  ∀ n a b : ℕ, 3 ≤ a → n+2 = 2^a*3^b → (n+1).Prime →
    ((b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b)) → Cycle n

set_option maxRecDepth 4000 in
theorem reduce_cycles (hc : LastCycles) (n : ℕ) (hn : 1 ≤ n) (hx : Nonexceptional n) :
    {p | Witness n p}.Infinite := by
  by_contra h
  obtain ⟨_,hp,a,b,ha,hab,hg⟩ := last_family hn hx h
  exact h (many hn (hc n a b ha hab hp hg))

set_option maxRecDepth 4000 in
theorem reduce (hc : LastCycles) (n : ℕ) (hn : 1 ≤ n) :
    (∀ p : ℕ, p.Prime → ¬ Irreducible ((polyS n).map (Int.castRingHom (ZMod p)))) ↔
      ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) :=
  SunPower.classify hn (reduce_cycles hc n hn)
end SunMirror
end

/- SunSupportRoot -/
section
namespace SunLinear
open OeisA217785 Polynomial

set_option maxRecDepth 4000 in
theorem conjecture_four (hs : Support) (n : ℕ) (hn : 1 ≤ n) :
    (∀ p : ℕ, p.Prime → ¬ Irreducible ((polyS n).map (Int.castRingHom (ZMod p)))) ↔
      ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) :=
  SunMirror.reduce (last hs) n hn
end SunLinear
end

/- Spiral -/
section
namespace SunSpiral
open SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
  [Q.LiesOver (Ideal.span {(2:ℤ)})] {e w h : ℕ} {x y z : 𝓞 L}

set_option maxRecDepth 4000 in
lemma two (he : Q.ramificationIdx ℤ = e) : Exact Q 2 e := by
  have h := ram_exact (p := 2) Q
  rwa [he,Nat.cast_ofNat] at h

set_option maxRecDepth 4000 in
lemma extend (he : Q.ramificationIdx ℤ = e) (hw : w ≤ e)
    (hx : x-1 ∈ Q^w) : x^2-1 ∈ Q^(2*w) := by
  have hsq := Ideal.mul_mem_mul hx hx
  have ht := Ideal.mul_mem_mul ((two he).lower hw) hx
  rw [two_mul, pow_add]
  convert (Q^w * Q^w).add_mem hsq ht using 1
  ring

set_option maxRecDepth 4000 in
lemma exactly (he : Q.ramificationIdx ℤ = e) (hw : w < e)
    (hx : Exact Q (x-1) w) : Exact Q (x^2-1) (2*w) := by
  have h0 := over_ne 2 Q
  have h2 := (hx.pow h0 2).add_hi (((two he).mul hx h0).lower (by omega))
  rwa [show (x-1)^2+(2:𝓞 L)*(x-1) = x^2-1 by ring] at h2

set_option maxRecDepth 4000 in
lemma climb (he : Q.ramificationIdx ℤ = e) (hlo : 0 < w) (hx : Exact Q (x-1) w)
    (hle : 2^h*w ≤ e) : Exact Q (x^(2^h)-1) (2^h*w) := by
  induction h with
  | zero => simpa using hx
  | succ h ih =>
    rw [pow_succ',mul_assoc, mul_comm 2 (2^h),pow_mul] at *
    have ht : 0 < 2^h*w := by positivity
    exact exactly he (by omega) (ih (by omega))

set_option maxRecDepth 4000 in
lemma split (he : Q.ramificationIdx ℤ = e) (hy : y ∉ Q)
    (_hw : e ≤ w) (ht : x^2-y^2 ∈ Q^(e+w+1)) :
    x-y ∈ Q^(w+1) ∨ x+y ∈ Q^(w+1) := by
  by_contra! ht'
  obtain ⟨h1,h2⟩ := ht'
  have hx := exact_ord Q (show x-y ≠ 0 by intro hz;rw [hz] at h1;simp at h1)
  have hz := exact_ord Q (show x+y ≠ 0 by intro hz;rw [hz] at h2;simp at h2)
  have h0 := over_ne 2 Q
  have hs := hx.mul hz h0
  rw [mul_comm,← sq_sub_sq] at hs
  have hm : e+w+1 ≤ ord Q (x-y)+ord Q (x+y) := by
    by_contra! h
    exact hs.2 (Ideal.pow_le_pow_right h ht)
  have hi : ord Q (x-y) ≤ w := le_of_not_gt fun h => h1 (hx.lower h)
  have hj : ord Q (x+y) ≤ w := le_of_not_gt fun h => h2 (hz.lower h)
  have hu := (Q^(e+1)).sub_mem (hz.lower (by omega)) (hx.lower (by omega))
  rw [show x+y-(x-y)=2*y by ring] at hu
  exact ((two he).mul (unit hy) h0).2 hu

set_option maxRecDepth 4000 in
lemma digits (he : Q.ramificationIdx ℤ = e) (hpos : 0 < h)
    (hx : x ∉ Q) (hx' : x^(2^h)+1 ∈ Q^(h*e+1))
    (hy' : y^(2^(h+1))-1 ∈ Q^((h+1)*e+1)) :
    ∃ k : ℕ, y^2-(x^k)^2 ∈ Q^(e+1) := by
  have aux (j : ℕ) (hj : j ≤ h) (hj0 : 0 < j) :
      ∃ k : ℕ, y^(2^j)-(x^k)^(2^j) ∈ Q^(j*e+1) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [pow_succ 2 h,pow_mul y,add_mul,one_mul,add_comm (h*e)] at hy'
      rcases split he (show (1:𝓞 L) ∉ Q from
        fun hs => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hs))
        (Nat.le_mul_of_pos_left _ hpos) (by simpa using hy' : (y^(2^h))^2 - 1^2 ∈ _) with g|g
      · exact ⟨0,by simpa using g⟩
      refine ⟨1,?_⟩
      rw [pow_one]
      convert (Q^(h*e+1)).sub_mem g hx' using 1
      ring
    | of_succ j hj ih =>
      obtain ⟨k,hk⟩ := ih (by omega)
      rw [pow_succ 2 j,pow_mul y,pow_mul (x^k),add_mul,one_mul,add_comm (j*e)] at hk
      have hk0 : (x^k)^(2^j) ∉ Q := fun hs =>
        hx (hQ.isPrime.mem_of_pow_mem _ (hQ.isPrime.mem_of_pow_mem _ hs))
      rcases split he hk0 (Nat.le_mul_of_pos_left _ hj0) hk with g|g
      · exact ⟨k,g⟩
      refine ⟨k+2^(h-j),?_⟩
      rw [pow_add x,mul_pow,← pow_mul x (2^(h-j)),← pow_add 2,Nat.sub_add_cancel (by omega : j ≤ h)]
      have hu : x^(2^h)+1 ∈ Q^(j*e+1) :=
        Ideal.pow_le_pow_right (Nat.add_le_add_right (Nat.mul_le_mul_right e (by omega)) _) hx'
      convert (Q^(j*e+1)).sub_mem g (Ideal.mul_mem_left _ ((x^k)^(2^j)) hu) using 1
      ring
  simpa using aux 1 hpos (by decide)
end SunSpiral
end

/- Labels -/
section
namespace SunSpiral
open SunNewton SunTower NumberField Finset MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
  [Q.LiesOver (Ideal.span {(2:ℤ)})] {e n w h : ℕ} {x y : 𝓞 L}

set_option maxRecDepth 4000 in
lemma near (he : Q.ramificationIdx ℤ = e) (hn : n+2 = 2^(h+1))
    (hr : x^(n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    x-1 ∈ Q ∧ x ∉ Q ∧ x^(2^(h+1))-1 ∈ Q^((h+1)*e+1) := by
  have H : x^(2^(h+1))-1 = (2:𝓞 L)^(h+1)*(x-1) := by
    have hcast : (((n+2:ℕ):𝓞 L)) = (2:𝓞 L)^(h+1) := by exact_mod_cast hn
    rw [← hn,hr,← hcast]
    push_cast
    ring
  have hm : x^(2^(h+1))-1 ∈ Q := by
    rw [H]
    apply Ideal.mul_mem_right
    exact Q.pow_mem_of_mem (by simpa using (under_nat (p := 2) Q).mpr (dvd_refl 2)) _ (by omega)
  have hx : x-1 ∈ Q := by
    let K := 𝓞 L ⧸ Q
    let f := Ideal.Quotient.mk Q
    let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
      rw [← map_natCast f]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _)))
    apply hQ.isPrime.mem_of_pow_mem (2^(h+1))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh : f (x^(2^(h+1))-1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub,map_pow,map_one] at hh
    change f _ = _
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,hh]
  have hu : x ∉ Q := by
    intro hh
    have h1 := Q.sub_mem hh hx
    rw [sub_sub_cancel] at h1
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  refine ⟨hx,hu,?_⟩
  rw [H,pow_succ Q]
  exact Ideal.mul_mem_mul (((two he).pow (over_ne 2 Q) _).1) hx

set_option maxRecDepth 4000 in
lemma top (he : Q.ramificationIdx ℤ = e) (hh : 0 < h)
    (hw : 2^h*w = e) (hw0 : 0 < w) (hx : Exact Q (1-x) w)
    (hp : x^(2^(h+1))-1 ∈ Q^((h+1)*e+1)) :
    x^(2^h)+1 ∈ Q^(h*e+1) ∧
    orderOf (Ideal.Quotient.mk (Q^(e+1)) (x^2)) = 2^h := by
  have ht := climb he hw0 (flip hx) hw.le
  rw [hw] at ht
  have hE : 0 < e := by rw [← hw];positivity
  have hle := Nat.le_mul_of_pos_left e hh
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hplus : x^(2^h)+1 ∈ Q^(h*e+1) := by
    rw [pow_succ 2 h,pow_mul x,add_mul,one_mul,add_comm (h*e)] at hp
    exact (split he h1 hle (by simpa using hp : (x^(2^h))^2 - 1^2 ∈ _)).resolve_left
      (fun h' => ht.2 (Ideal.pow_le_pow_right (by omega) h'))
  refine ⟨hplus,?_⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  apply orderOf_eq_prime_pow
  · rw [← map_pow,← pow_mul,← pow_succ']
    intro hz
    exact ht.2 (Ideal.Quotient.eq.mp (hz.trans (map_one _).symm))
  rw [← map_pow,← pow_mul,← pow_succ']
  rw [← map_one (Ideal.Quotient.mk (Q^(e+1)))]
  exact Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (by rw [Nat.succ_mul];omega) hp)

set_option maxRecDepth 4000 in
lemma lower (he : Q.ramificationIdx ℤ = e)
    (hw : e < 2^h*w) (hx : Exact Q (1-x) w) :
    x^(2^h)-1 ∈ Q^(e+1) := by
  have step (j : ℕ) : x^(2^j)-1 ∈ Q^(min (2^j*w) (e+1)) := by
    induction j with
    | zero => simp only [pow_zero,one_mul,pow_one]; exact (flip hx).lower (min_le_left _ _)
    | succ j ih =>
      rw [pow_succ 2 j,pow_mul x,mul_comm (2^j),mul_assoc]
      by_cases hm : 2^j*w ≤ e
      · rw [min_eq_left (by omega : 2^j*w ≤ e+1)] at ih
        exact Ideal.pow_le_pow_right (min_le_left _ _) (extend he hm ih)
      rw [min_eq_right (by omega : e+1 ≤ 2^j*w)] at ih
      rw [min_eq_right (by omega : e+1 ≤ 2*(2^j*w))]
      convert Ideal.mul_mem_left _ (x^(2^j)+1) ih using 1
      ring
  simpa only [min_eq_right (show e+1 ≤ 2^h*w by omega)] using step h
variable {A : Type} [Fintype A]

set_option maxRecDepth 4000 in
lemma fiber (he : Q.ramificationIdx ℤ = e)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = h+1)
    (i : A) (hi : Exact Q (1-x i) w) (hxi : ∀ k, x k ∉ Q)
    (hl : w < e) :
    (univ.filter fun k => Ideal.Quotient.mk (Q^(e+1)) ((x k)^2) =
      Ideal.Quotient.mk (Q^(e+1)) ((x i)^2)).card ≤ 2 := by
  obtain ⟨B,hB,hc',_,_,hout,_⟩ := SunQuart.ball hc x hx hu hr ha
    (by omega : 0 < h+1) he i hi (hxi i) (by simpa using hl)
  apply le_trans _ hc'.le
  apply card_le_card
  intro k hk
  by_contra hd
  have h1 := hout k hd
  norm_num at h1
  have ht := exact_ord Q (sub_ne_zero.mpr (hx.ne (show i ≠ k by rintro rfl;contradiction)))
  have hz := (two he).mul (unit (hxi k)) (over_ne 2 Q)
  have hh := ht.add_hi (hz.lower (by omega))
  rw [show x i-x k+2*x k = x i+x k by ring] at hh
  have hsq := hh.mul ht (over_ne 2 Q)
  rw [← sq_sub_sq] at hsq
  exact hsq.2 (Ideal.pow_le_pow_right (by omega : ord Q (x i-x k)+ord Q (x i-x k)+1 ≤ e+1) (Ideal.Quotient.eq.mp (mem_filter.mp hk).2.symm))
end SunSpiral
end

/- Det -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset Matrix MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] {q e h w : ℕ}

set_option maxRecDepth 4000 in
lemma square {R : Type} [CommRing R] (r : Fin q → R) :
    (vandermonde r).det ^ 2 = (-1 : R)^(q * (q-1) / 2) *
      ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin q)), (r i - r j) := by
  have hsum : ∑ i : Fin q, (Ioi i).card = q * (q-1) / 2 := by
    simp_rw [Fin.card_Ioi]
    rw [← Finset.sum_range (f := fun i => q - 1 - i), ← sum_range_id]
    exact sum_range_reflect (fun i => i) q
  rw [det_vandermonde, ← hsum, ← prod_pow_eq_pow_sum,
    ← prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => r j - r i), ← prod_mul_distrib,
    ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const, ← prod_mul_distrib, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
lemma odd_action (he : Q.ramificationIdx ℤ = e) (hpos : 0 < e)
    (hq : Even q) (hw : q*w = e)
    (r : Fin q → 𝓞 L)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin q))
    (hπ : ∀ σ i, r (π σ i) = σ.val • r i)
    (hd : ∀ i, Exact Q (∏ j ∈ ({i}ᶜ : Finset (Fin q)), (r i - r j)) (h*e+w)) :
    ∃ σ, sign (π σ) ≠ 1 := by
  by_contra! hsign
  let V := vandermonde r
  have fixed (σ : Q.inertia Gal(L/ℚ)) : σ.val • V.det = V.det := by
    let F := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val
    have hmat : V.map F = V.submatrix (π σ) id := by
      ext i j
      simp only [V,Matrix.map_apply,vandermonde_apply,submatrix_apply,id_eq,hπ,map_pow]
      rfl
    change F V.det = V.det
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    rw [hmat,det_permute,hsign]
    simp
  have h0 := over_ne 2 Q
  have hp := exact_prod h0 _ (fun _ => h*e+w) hd univ
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hp
  have hu : (-1:𝓞 L) ∉ Q := fun h' => (Ideal.IsPrime.ne_top (I := Q) inferInstance)
    ((Ideal.eq_top_iff_one _).mpr (by simpa using Q.neg_mem h'))
  have hs := ((unit hu).pow h0 (q*(q-1)/2)).mul hp h0
  rw [← square,mul_zero,zero_add] at hs
  have hn : V.det ≠ 0 := fun h' => hs.nz (by change V.det^2 = _;simp [h'])
  have hx := exact_ord Q hn
  have hdiv := fixed_dvd 2 Q fixed hx
  rw [he] at hdiv
  obtain ⟨b,hb⟩ := hdiv
  have heq := hs.unique (hx.pow h0 2)
  rw [mul_add,hw,hb] at heq
  obtain ⟨k,hk⟩ := hq
  have heq' : (q*h+1)*e = (2*b)*e := by
    rw [add_mul,one_mul,mul_assoc,heq]
    ring
  have ht := Nat.eq_of_mul_eq_mul_right hpos heq'
  rw [hk,add_mul] at ht
  omega
end SunSpiral
end

/- Pattern -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] {f : Perm A} {D d : ℕ}

set_option maxRecDepth 4000 in
lemma sizes (hD : D = 2^d) (hno : ∀ i, (f^D) i ≠ i) (hfour : f^(4*D) = 1)
    (g : Perm A) (hg : g ∈ f.cycleFactorsFinset) :
    g.support.card = 2*D ∨ g.support.card = 4*D := by
  have hcy := (mem_cycleFactorsFinset_iff.mp hg).1
  obtain ⟨i,hi⟩ := hcy.nonempty_support
  have hc := cycle_is_cycleOf hi hg
  have hd := (f.orderOf_cycleOf_dvd_orderOf i).trans (orderOf_dvd_of_pow_eq_one hfour)
  rw [← hc,hcy.orderOf,hD,show 4*2^d = 2^(d+2) by ring] at hd
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hl : d < k := by
    by_contra! h
    have hd' : orderOf g ∣ D := by rw [hcy.orderOf,he,hD];exact pow_dvd_pow _ h
    apply hno i
    rw [← cycleOf_pow_apply_self,← hc]
    obtain ⟨r,hr⟩ := hd'
    rw [hr,pow_mul,pow_orderOf_eq_one,one_pow,one_apply]
  rw [he,hD]
  rcases (by omega : k = d+1 ∨ k = d+2) with rfl|rfl
  · left;ring
  · right;ring

set_option maxRecDepth 4000 in
lemma pattern (hD : D = 2^d) (hc : Fintype.card A = 8*D) (hs : sign f ≠ 1)
    (hno : ∀ i, (f^D) i ≠ i) (hfour : f^(4*D) = 1) :
    f^(2*D) ≠ 1 ∧ (f^(2*D)).support.card ≤ 4*D := by
  have hpos : 0 < D := hD ▸ (by positivity : 0 < 2^d)
  have hfull : f.support = univ := eq_univ_of_forall fun i =>
    mem_support.mpr fun h => hno i (pow_apply_eq_self_of_apply_eq_self h D)
  have ht := sum_cycleType f
  rw [hfull,card_univ,hc] at ht
  have hsum : ∑ g ∈ f.cycleFactorsFinset, g.support.card = 8*D := ht
  have hf := sizes hD hno hfour
  let S := f.cycleFactorsFinset
  have hlo : 2 ≤ S.card := by
    have hle : 8*D ≤ ∑ _g ∈ S, 4*D := hsum ▸ sum_le_sum fun g hg =>
      (hf g hg).elim (fun he => by omega) le_of_eq
    rw [sum_const,smul_eq_mul] at hle
    by_contra! hh
    nlinarith
  have hhi : S.card ≤ 4 := by
    have hle : ∑ _g ∈ S, 2*D ≤ 8*D := hsum ▸ sum_le_sum fun g hg =>
      (hf g hg).elim (fun he => he.ge) (fun he => by omega)
    rw [sum_const,smul_eq_mul] at hle
    by_contra! hh
    nlinarith
  have hcard : S.card = 3 := by
    by_contra hh
    apply hs
    rw [sign_of_cycleType,ht,cycleType_def,Multiset.card_map]
    change (-1:ℤˣ)^(8*D+S.card) = 1
    exact Even.neg_one_pow (even_iff_two_dvd.mpr (by omega))
  obtain ⟨u,v,z,huv,huz,hvz,he⟩ := card_eq_three.mp hcard
  have hu := hf u (by change u ∈ S;rw [he];simp)
  have hv := hf v (by change v ∈ S;rw [he];simp)
  have hz := hf z (by change z ∈ S;rw [he];simp)
  change (∑ g ∈ S, g.support.card) = _ at hsum
  rw [he,sum_insert (by simp [huv,huz]),sum_insert (by simp [hvz]),sum_singleton] at hsum
  have hex : ∃ g ∈ S, g.support.card = 4*D ∧ ∀ t ∈ S, t ≠ g → t.support.card = 2*D := by
    rw [he]
    simp only [mem_insert,mem_singleton]
    rcases hu with hu|hu
    · rcases hv with hv|hv
      · refine ⟨z,by simp,by omega,?_⟩
        rintro t (rfl|rfl|rfl) hne <;> first | assumption | contradiction
      · refine ⟨v,by simp,hv,?_⟩
        rintro t (rfl|rfl|rfl) hne <;> first | assumption | contradiction | omega
    · refine ⟨u,by simp,hu,?_⟩
      rintro t (rfl|rfl|rfl) hne <;> first | contradiction | omega
  obtain ⟨g,hg,hg',hrest⟩ := hex
  have hcy := (mem_cycleFactorsFinset_iff.mp hg).1
  constructor
  · intro h
    have hd : orderOf g ∣ 2*D := by
      obtain ⟨x,hx⟩ := hcy.nonempty_support
      rw [cycle_is_cycleOf hx hg]
      exact (f.orderOf_cycleOf_dvd_orderOf x).trans (orderOf_dvd_of_pow_eq_one h)
    rw [hcy.orderOf,hg'] at hd
    have := Nat.le_of_dvd (by omega : 0 < 2*D) hd
    omega
  rw [← hg']
  apply card_le_card
  intro i hi
  have hfi := support_pow_le f _ hi
  have hmem := cycleOf_mem_cycleFactorsFinset_iff.mpr hfi
  by_cases heq : f.cycleOf i = g
  · rw [← heq,mem_support,cycleOf_apply_self]
    exact mem_support.mp hfi
  have hc' := hrest _ hmem heq
  have hord := (isCycle_cycleOf _ (mem_support.mp hfi)).orderOf.trans hc'
  apply False.elim
  apply mem_support.mp hi
  rw [← cycleOf_pow_apply_self,← hord,pow_orderOf_eq_one,one_apply]
end SunSpiral
end

/- Powers -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A B R I : Type} [Monoid R] [Group I] {u d q D : ℕ}

set_option maxRecDepth 4000 in
lemma power_lift (hu : Odd u) (d : ℕ) :
    ∃ t, u^(2^(d+1)) = 1+2^(d+3)*t := by
  induction d with
  | zero =>
    obtain ⟨k,rfl⟩ := hu
    rcases Nat.even_or_odd k with h|h
    · obtain ⟨m,rfl⟩ := h
      exact ⟨2*m^2+m,by ring⟩
    obtain ⟨m,rfl⟩ := h
    exact ⟨2*m^2+3*m+1,by ring⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(d+2)*t^2,?_⟩
    rw [pow_succ 2 (d+1),pow_mul,ht]
    ring

set_option maxRecDepth 4000 in
lemma five (d : ℕ) : ∃ t : ℕ, 5^(2^(d+1)) = 1+2^(d+3)*(2*t+1) := by
  induction d with
  | zero => exact ⟨1,rfl⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(d+1)*(2*t+1)^2,?_⟩
    rw [pow_succ 2 (d+1),pow_mul,ht]
    ring

set_option maxRecDepth 4000 in
lemma four_five {x : R} (ho : orderOf x = 2^(d+4)) : x^(5^(2^(d+1))) ≠ x := by
  intro he
  obtain ⟨k,hk⟩ := five d
  have ht : x^(2^(d+3)*(2*k+1)) = 1 := by
    have hp := pow_orderOf_eq_one x
    rw [ho] at hp
    rw [hk,pow_add,pow_one] at he
    have hne : 1 ≤ 2^(d+4) := Nat.succ_le_of_lt (by positivity)
    have hl := congrArg (fun z => x^(2^(d+4)-1)*z) he
    rwa [← mul_assoc,← pow_succ, Nat.sub_add_cancel hne,hp,one_mul] at hl
  have hd := orderOf_dvd_of_pow_eq_one ht
  rw [ho,pow_succ 2 (d+3),Nat.mul_dvd_mul_iff_left (by positivity)] at hd
  omega

set_option maxRecDepth 4000 in
lemma by_power {z : B → R} [MulAction I B] {σ : I} (hs : ∀ i, z (σ • i) = z i ^ u)
    (k : ℕ) (i : B) : z (σ^k • i) = z i ^ (u^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_smul,hs,ih,← pow_mul,pow_succ]

set_option maxRecDepth 4000 in
lemma close_power {x : R} (hu : Odd u) (hx : x^(2^(d+3)) = 1) :
    x^(u^(2^(d+1))) = x := by
  obtain ⟨t,ht⟩ := power_lift hu d
  rw [ht,pow_add,pow_mul,hx,one_pow,pow_one,mul_one]

set_option maxRecDepth 4000 in
lemma full_power {x : R} (hu : Odd u) (hx : x^(2^(d+4)) = 1) :
    x^(u^(2*2^(d+1))) = x := by
  rw [← pow_succ']
  exact close_power hu hx

set_option maxRecDepth 4000 in
lemma odd_mul {x : R} (hx : orderOf x = 2^(d+4)) (hu : orderOf (x^u) = 2^(d+4)) :
    Odd u := by
  rcases Nat.even_or_odd u with h|h
  · obtain ⟨k,rfl⟩ := h
    have ht : (x^(k+k))^(2^(d+3)) = 1 := by
      rw [← pow_mul,show (k+k)*2^(d+3) = 2^(d+4)*k by ring,pow_mul,← hx,pow_orderOf_eq_one,one_pow]
    have hd := orderOf_dvd_of_pow_eq_one ht
    rw [hu,Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at hd
    omega
  exact h

set_option maxRecDepth 4000 in
lemma five_exists [Fintype A] {r : A → R} {x : R}
    (hc : Fintype.card A = 2^(d+4)) (hord : orderOf x = 2^(d+4))
    (ho : ∀ i, orderOf (r i) = 2^(d+4))
    (hp : ∀ i, ∃ k : ℕ, r i = x^k)
    (hf : ∀ i, (univ.filter fun j => r j = r i).card ≤ 2) :
    ∃ i, r i = x^5 := by
  let T := (range (2^(d+3))).image fun k => x^(2*k+1)
  have hsub : univ.image r ⊆ T := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk⟩ := hp i
    obtain ⟨l,rfl⟩ := odd_mul hord (hk ▸ ho i)
    refine mem_image.mpr ⟨l % 2^(d+3),mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    rw [hk]
    conv_rhs =>
      rw [← Nat.mod_add_div l (2^(d+3)),mul_add,← mul_assoc,← pow_succ',add_right_comm,
        pow_add,pow_mul,← hord,pow_orderOf_eq_one,one_pow,mul_one]
  have hb : (univ : Finset A).card ≤ 2 * (univ.image r).card := by
    apply card_le_mul_card_image_of_maps_to (f := r) (fun i hi => mem_image_of_mem _ hi)
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hf i
  have hm : T.card ≤ 2^(d+3) := card_image_le.trans (card_range _).le
  rw [card_univ,hc,pow_succ 2 (d+3)] at hb
  have heq := eq_of_subset_of_card_le hsub (by omega)
  have ht : x^5 ∈ T := mem_image.mpr ⟨2,mem_range.mpr
    (lt_of_lt_of_le (by decide : 2 < 2^3) (Nat.pow_le_pow_right (by decide) (by omega))),rfl⟩
  rw [← heq] at ht
  obtain ⟨i,_,hi⟩ := mem_image.mp ht
  exact ⟨i,hi⟩
end SunSpiral
end

/- Action -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A B R I : Type} [Monoid R] [Group I] [MulAction I B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {d : ℕ}

omit [Fintype B] [DecidableEq B] in
set_option maxRecDepth 4000 in
lemma choose_odd (π : I →* Perm A) (o : B) (z : B → R)
    (hodd : ∃ σ, sign (π σ) ≠ 1)
    (ho : orderOf (z o) = 2^(d+4))
    (h5 : ∃ σ : I, z (σ • o) = z o ^ 5)
    (hp : ∀ σ : I, ∃ u : ℕ, z (σ • o) = z o ^ u)
    (he : ∀ (σ : I) (u : ℕ), z (σ • o) = z o ^ u → ∀ i, z (σ • i) = z i ^ u) :
    ∃ σ : I, sign (π σ) ≠ 1 ∧ z (σ^(2^(d+1)) • o) ≠ z o := by
  obtain ⟨σ,hσ⟩ := hodd
  obtain ⟨τ,hτ⟩ := h5
  let D := 2^(d+1)
  have ht : z (τ^D • o) ≠ z o := by rw [by_power (he τ _ hτ)];exact four_five ho
  by_cases h : sign (π τ) = 1
  · by_cases hs : z (σ^D • o) = z o
    · refine ⟨τ*σ,by rwa [map_mul,map_mul,h,one_mul],?_⟩
      obtain ⟨u,hu⟩ := hp σ
      have hm (i : B) : z ((τ*σ) • i) = z i ^ (u*5) := by
        rw [mul_smul,he τ _ hτ,he σ _ hu,pow_mul]
      rw [by_power hm,mul_pow,pow_mul,← by_power (he σ _ hu)]
      change z (σ^D • o)^(5^D) ≠ z o
      rw [hs]
      exact four_five ho
    exact ⟨σ,hσ,hs⟩
  exact ⟨τ,h,ht⟩

omit [Monoid R] in
set_option maxRecDepth 4000 in
lemma twice {z : B → R} (hf : ∀ i, (univ.filter fun j => z j = z i).card ≤ 2)
    (τ : I) (i : B) (h : z (τ • i) = z i) (h' : z (τ • τ • i) = z i) :
    τ • τ • i = i := by
  by_cases hh : τ • i = i
  · rw [hh,hh]
  by_contra hn
  have hne : τ • τ • i ≠ τ • i := fun ht => hh (MulAction.injective τ ht)
  have ht : ({τ • τ • i,τ • i,i} : Finset B) ⊆ univ.filter fun j => z j = z i := by
    simp [insert_subset_iff,h,h']
  have hc := (card_le_card ht).trans (hf i)
  simp [hne,hn,hh] at hc

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
lemma isolate (π : I →* Perm A) (f : A → B) (hinj : Function.Injective f)
    (heq : ∀ σ i, f (π σ i) = σ • f i)
    (htr : ∀ i j, ∃ σ : I, σ • f i = f j)
    (ha : Fintype.card A = 2^(d+4))
    (hodd : ∃ σ, sign (π σ) ≠ 1)
    (o : A) (z : B → R)
    (ho : ∀ i, orderOf (z (f i)) = 2^(d+4))
    (hl : ∀ j, j ∉ Set.range f → z j ^ (2^(d+3)) = 1)
    (hf : ∀ i, (univ.filter fun j => z j = z i).card ≤ 2)
    (hp : ∀ i, ∃ k : ℕ, z i = z (f o) ^ k)
    (he : ∀ (σ : I) (u : ℕ), z (σ • f o) = z (f o) ^ u → ∀ i, z (σ • i) = z i ^ u) :
    ∃ σ : I, (∃ j : B, σ • j ≠ j) ∧ (univ.filter fun j : B => σ • j ≠ j).card ≤ 2^(d+3) := by
  have hf' (i : A) : (univ.filter fun j => z (f j) = z (f i)).card ≤ 2 := by
    apply le_trans _ (hf (f i))
    apply card_le_card_of_injOn f _ hinj.injOn
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  obtain ⟨i,hi⟩ := five_exists (r := fun i => z (f i)) ha (ho o) ho (fun i => hp _) hf'
  obtain ⟨τ,hτ⟩ := htr o i
  obtain ⟨σ,hσ,hs⟩ := choose_odd π (f o) z hodd (ho o) ⟨τ,by rw [hτ];exact hi⟩
    (fun σ => hp _) he
  obtain ⟨u,hu⟩ := hp (σ • f o)
  have huo : Odd u := odd_mul (ho o) (by rw [← hu,← heq,ho])
  let D := 2^(d+1)
  have hno (j : A) : (π σ ^ D) j ≠ j := by
    intro h
    obtain ⟨γ,hγ⟩ := htr j o
    obtain ⟨v,hv⟩ := hp (γ • f o)
    have hx := congrArg f h
    rw [← map_pow,heq] at hx
    apply hs
    rw [by_power (he σ _ hu),← hγ,he γ _ hv,← pow_mul,mul_comm,pow_mul,← by_power (he σ _ hu)]
    rw [show σ ^ (2^(d+1)) • f j = _ from hx]
  have close (j : B) : z (σ^(2*D) • j) = z j := by
    rw [by_power (he σ _ hu)]
    refine full_power huo ?_
    obtain ⟨t,ht⟩ := hp j
    rw [ht,← pow_mul,mul_comm,pow_mul,← ho o,pow_orderOf_eq_one,one_pow]
  have hfour : π σ ^ (4*D) = 1 := by
    ext j
    apply hinj
    rw [← map_pow,heq,one_apply,show 4*D=2*D+2*D by omega,pow_add,mul_smul]
    exact twice hf _ _ (close _) ((close _).trans (close _))
  have hlow (j : B) (hj : j ∉ Set.range f) : σ^(2*D) • j = j := by
    have hm : z (σ^D • j) = z j := by rw [by_power (he σ _ hu)];exact close_power huo (hl j hj)
    have hq := close j
    rw [two_mul,pow_add,mul_smul] at hq ⊢
    exact twice hf _ _ hm hq
  have hcard : Fintype.card A = 8*D := by rw [ha];unfold D;ring
  obtain ⟨hne,hsize⟩ := pattern (show D = 2^(d+1) from rfl) hcard hσ hno hfour
  refine ⟨σ^(2*D),?_,?_⟩
  · by_contra! h
    apply hne
    ext j
    apply hinj
    rw [← map_pow,heq,h,one_apply]
  have hsub : (univ.filter fun j => σ^(2*D) • j ≠ j) ⊆ (π σ^(2*D)).support.image f := by
    intro j hj
    have hm := (mem_filter.mp hj).2
    obtain ⟨t,rfl⟩ := (by_contra fun h => hm (hlow _ h) : j ∈ Set.range f)
    refine mem_image.mpr ⟨t,mem_support.mpr ?_,rfl⟩
    intro h
    apply hm
    rw [← heq, map_pow,h]
  exact (card_le_card hsub).trans (card_image_le.trans (hsize.trans (by unfold D;exact le_of_eq (by ring))))
end SunSpiral
end

/- Greatest -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype A]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(2 : ℤ)})] {n d e h : ℕ}

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
lemma layer_sign (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (ha : ((n+2)*(n+2-1)).factorization 2 = h+1) (hh : 0 < h)
    (heq : Q.ramificationIdx ℤ = e) (hpos : 0 < e) (hxi : ∀ i, x i ∉ Q)
    (f : Fin (2^h) → A) (hinj : Function.Injective f)
    (hf : ∀ i, i ∈ Set.range f ↔ 2^h*ord Q (1-x i) = e)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin (2^h))) (hπ : ∀ σ i, f (π σ i) = σ • f i) :
    ∃ σ, sign (π σ) ≠ 1 := by
  let o : Fin (2^h) := ⟨0,by positivity⟩
  let w := ord Q (1-x (f o))
  have hw : 2^h*w = e := (hf _).mp ⟨o,rfl⟩
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left (hw.symm ▸ hpos)
  have hqi : 0 < 2^h := by positivity
  have hiff (i : A) : i ∈ Set.range f ↔ ord Q (1-x i) = w := by
    rw [hf,← hw,mul_right_inj' hqi.ne']
  apply odd_action (h := h) heq hpos (even_iff_two_dvd.mpr (dvd_pow_self _ hh.ne'))
    hw (fun i => x (f i)) π (fun σ i => by rw [hπ];exact he σ.val _)
  intro i
  have hi : Exact Q (1-x (f i)) w := by
    rw [← (hiff _).mp ⟨i,rfl⟩]
    exact exact_ord Q (sub_ne_zero.mpr (hu _).symm)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hlt : 2^l*w < e := by
    rw [← hw,pow_succ,mul_right_comm]
    have : 0 < 2^l*w := by positivity
    omega
  obtain ⟨B,_,hB,ht,_,_,hval⟩ := SunQuart.ball hc x hx hu hr ha
    (by omega : l < l+1+1) heq (f i) hi (hxi _) hlt
  have heB : B = univ.image f := eq_of_subset_of_card_le (fun j hj => by
    obtain ⟨t,rfl⟩ := (hiff j).mpr (hval j hj)
    exact mem_image_of_mem _ (mem_univ t))
    (by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin,hB])
  rw [heB] at ht
  have hp : (∏ j ∈ ({i}ᶜ : Finset _), (x (f i) - x (f j))) =
      ∏ j ∈ (univ.image f).erase (f i), (x (f i)-x j) := by
    refine prod_bij (fun j _ => f j) ?_ (fun _ _ _ _ h => hinj h) ?_ (fun _ _ => rfl)
    · intro j hj
      exact mem_erase.mpr ⟨hinj.ne (by simpa using hj),mem_image_of_mem _ (mem_univ _)⟩
    intro j hj
    obtain ⟨hj',hm⟩ := mem_erase.mp hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hm
    exact ⟨k,by simpa using (show k ≠ i from fun h => hj' (congrArg f h)),rfl⟩
  rwa [hp]
end SunSpiral
end

/- Orbit -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype A]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(2 : ℤ)})] {n d e h : ℕ}

omit [IsGalois ℚ L] [Fintype A] [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})] in
set_option maxRecDepth 4000 in
lemma transport (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (o : A) (e : ℕ) (σ : Q.inertia Gal(L/ℚ)) (u : ℕ) :
    let z (i : A) := Ideal.Quotient.mk (Q^(e+1)) ((x i)^2)
    (∀ i, ∃ k : ℕ, z i = z o ^ k) → z (σ • o) = z o ^ u → ∀ i, z (σ • i) = z i ^ u := by
  intro z hz hu i
  obtain ⟨k,hk⟩ := hz i
  rw [hk,← pow_mul,mul_comm,pow_mul,← hu]
  unfold z at hk ⊢
  rw [← map_pow] at hk ⊢
  have h := SunLift.preserves σ _ (Ideal.Quotient.eq.mp hk)
  rw [smul_sub,smul_pow',smul_pow',smul_pow',← he,← he] at h
  exact Ideal.Quotient.eq.mpr h

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem small (hn : n+2 = 2^(d+5)) (hc : Fintype.card A = n)
    (x : A → 𝓞 L) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {((2:ℕ):ℤ)})] :
    ∃ σ : Q.inertia Gal(L/ℚ), (∃ j : A, σ • j ≠ j) ∧
      (univ.filter fun j : A => σ • j ≠ j).card ≤ 2^(d+3) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by
    simpa using (inferInstance : Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}))
  let h := d+4
  have hh : 0 < h := by unfold h;omega
  let e := Q.ramificationIdx ℤ
  let I := Q.inertia Gal(L/ℚ)
  have hpos : 0 < e := (two rfl).pos.mpr (by
    simpa using (under_nat (p := 2) Q).mpr (dvd_refl _))
  have ha : ((n+2)*(n+2-1)).factorization 2 = h+1 := by
    have h2 : 2 ∣ n+2 := by rw [hn];exact dvd_pow_self _ (by omega)
    rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ n+2-1),add_zero,hn,
      Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  obtain ⟨b,hb,hb'⟩ := SunBinary.level_orbit (p := 2) le_rfl ha hc x hx hu he hr hh
    (by omega : h < h+1) Q
  simp only [width,if_neg hh.ne',show 2-1=1 by decide,mul_one] at hb hb'
  let O := orbit I b
  let t : Fin (2^h) ≃ O := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard O).trans hb)).symm
  let f (i : Fin (2^h)) := (t i).val
  have hinj : Function.Injective f := Subtype.val_injective.comp t.injective
  have hf (i : A) : i ∈ Set.range f ↔ 2^h*ord Q (1-x i) = e := by
    rw [← hb' i]
    constructor
    · rintro ⟨j,rfl⟩;exact (t j).prop
    intro hi
    exact ⟨t.symm ⟨i,hi⟩,congrArg Subtype.val (t.apply_symm_apply ⟨i,hi⟩)⟩
  let π := t.symm.permCongrHom.toMonoidHom.comp (toPermHom I O)
  have hπ (σ : I) (i : Fin (2^h)) : f (π σ i) = σ • f i := by
    change (t (t.symm ((toPermHom I O σ) (t i)))).val = _
    rw [t.apply_symm_apply]
    rfl
  have htr (i j : Fin (2^h)) : ∃ σ : I, σ • f i = f j := by
    change f j ∈ orbit I (f i)
    rw [orbit_eq_iff.mpr (show f i ∈ orbit I b from (t i).prop)]
    exact (t j).prop
  have hn' : n+2 = 2^(h+1) := hn
  have hy (i : A) := near (Q := Q) rfl hn' (hr i)
  have hxi (i : A) := (hy i).2.1
  have hodd := layer_sign hc x hx hu hr he ha hh rfl hpos hxi f hinj hf π hπ
  let z (i : A) := Ideal.Quotient.mk (Q^(e+1)) ((x i)^2)
  have hi (i : A) := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  have hw (i : A) : 0 < ord Q (1-x i) := (hi i).pos.mpr (by simpa [neg_sub] using Q.neg_mem (hy i).1)
  have bounds (i : A) : ord Q (1-x i) < e ∧ e ≤ 2^h*ord Q (1-x i) := by
    obtain ⟨r,hr',hr''⟩ := SunBinary.root_order (by omega) hpos le_rfl ha rfl (hr i) (hi i) (hw i)
    by_cases hz : r = 0
    · simp [width,hz] at hr''
      omega
    simp only [width,if_neg hz,show 2-1=1 by decide,mul_one] at hr''
    exact ⟨hr'' ▸ lt_mul_of_one_lt_left (hw i) (one_lt_pow₀ (by decide) hz),
      hr'' ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have htop (i : Fin (2^h)) :=
    top (Q := Q) rfl hh ((hf _).mp ⟨i,rfl⟩) (hw _) (hi _) (hy (f i)).2.2
  let o : Fin (2^h) := ⟨0,by positivity⟩
  have hp (i : A) : ∃ k : ℕ, z i = z (f o)^k := by
    obtain ⟨k,hk⟩ := digits (Q := Q) rfl hh (hxi _) (htop o).1 (hy i).2.2
    refine ⟨k,?_⟩
    unfold z
    rw [← map_pow,← pow_mul,mul_comm, pow_mul]
    exact Ideal.Quotient.eq.mpr hk
  have hl (j : A) (hj : j ∉ Set.range f) : z j ^ (2^(d+3)) = 1 := by
    have hd := lt_of_le_of_ne (bounds j).2 (Ne.symm (mt (hf j).mpr hj))
    unfold z
    rw [← map_pow,← pow_mul,← pow_succ',← map_one (Ideal.Quotient.mk (Q^(e+1)))]
    exact Ideal.Quotient.eq.mpr (lower rfl hd (hi j))
  exact isolate (d := d) π f hinj hπ htr (Fintype.card_fin _) hodd o z
    (fun i => (htop i).2) hl
    (fun i => fiber rfl hc x hx hu hr ha i (hi i) hxi (bounds i).1)
    hp (fun σ u => transport x he (f o) e σ u hp)
end SunSpiral
end

/- Pure -/
section
namespace SunSpiral
open Polynomial OeisA217785 SunFamilies NumberField MulAction
open scoped Classical

set_option maxRecDepth 4000 in
theorem pure : SunLinear.Pure := by
  intro n a ha _ hn _ f A G hi _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' ha
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨σ,⟨j,hj⟩,hm⟩ := small hn hc x hx hu he hr Q
  let g := toPermHom f.Gal A σ.val
  have hne : g ≠ 1 := fun h => hj (show g j = j by rw [h];rfl)
  refine ⟨g,⟨σ.val,rfl⟩,hne,?_⟩
  rw [hn, show 2^(d+5) = 4*2^(d+3) by ring]
  have hsupport : g.support = Finset.univ.filter (fun j : A => σ • j ≠ j) := by
    ext j
    rw [Equiv.Perm.mem_support,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    rfl
  rw [hsupport]
  apply Nat.mul_le_mul_left
  convert hm using 2
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
end SunSpiral
end

/- Pairs -/
section
namespace SunPairs
open Finset MulAction Function
open scoped Classical
variable {A B I : Type} [Group I] [MulAction I A] {K d : ℕ}

set_option maxRecDepth 4000 in
structure Labels (I : Type) [Group I] [MulAction I A] (f : A → B) : Prop where
  eqv : ∀ (ρ : I) {i j}, f i = f j → f (ρ • i) = f (ρ • j)
  commute : ∀ (ρ τ : I) i, f (ρ • τ • i) = f (τ • ρ • i)
  pair : ∀ {i j k}, f j = f i → f k = f i → j ≠ i → k ≠ i → j = k
variable {f : A → B} (F : Labels I f) {σ τ : I} {i j : A}

include F
set_option maxRecDepth 4000 in
lemma backward (ρ : I) (h : f (ρ • i) = f (ρ • j)) : f i = f j := by
  simpa using F.eqv ρ⁻¹ h

set_option maxRecDepth 4000 in
lemma flip (h : f (σ • i) = f i) : σ • σ • i = i := by
  by_cases hh : σ • i = i
  · rw [hh,hh]
  by_contra hn
  exact hh (MulAction.injective σ (F.pair ((F.eqv σ h).trans h) h hn hh))

set_option maxRecDepth 4000 in
lemma same (hc : ∀ i, f (σ • i) = f i) (h : f i = f j) (hj : σ • j = j) :
    σ • i = i := by
  by_cases he : i = j
  · rwa [he]
  by_contra hn
  exact he (MulAction.injective σ ((F.pair (hc i) h.symm hn (Ne.symm he)).trans hj.symm))

set_option maxRecDepth 4000 in
lemma either_way (hc : ∀ i, f (σ • i) = f i) (hn : τ • σ • i ≠ σ • τ • i) :
    (σ • i ≠ i ∧ σ • τ • i = τ • i) ∨ (σ • τ • i ≠ τ • i ∧ σ • i = i) := by
  by_cases h : σ • i = i
  · exact Or.inr ⟨fun h' => hn (by rw [h,h']),h⟩
  exact Or.inl ⟨h,by_contra fun hh =>
    hn (F.pair (F.eqv τ (hc i)) (hc _) (fun h' => h (MulAction.injective τ h')) hh)⟩

set_option maxRecDepth 4000 in
lemma distinct (hK : K = 2^d) (hc : ∀ i, f (σ^K • i) = f i) (hi : σ^K • i ≠ i) :
    Injective (fun k : Fin K => f (σ^k.val • i)) := by
  let g := fun i : A => σ • i
  have hg (k : ℕ) : g^[k] i = σ^k • i := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply',ih,pow_succ',mul_smul]
  have hper (k : ℕ) : minimalPeriod g i ∣ k ↔ σ^k • i = i := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd]
    exact (congrArg (fun z => z = i) (hg k)).to_iff
  have hd : minimalPeriod g i ∣ 2^(d+1) := by
    rw [hper,pow_succ',← hK,two_mul,pow_add,mul_smul]
    exact flip F (hc _)
  obtain ⟨l,hl,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have he' : minimalPeriod g i = 2*K := by
    by_cases hh : l ≤ d
    · exact False.elim (hi ((hper _).mp (by rw [he,hK]; exact pow_dvd_pow _ hh)))
    rw [he, show l=d+1 by omega, pow_succ',hK]
  have small (a b : Fin K) (hab : a ≤ b)
      (h : f (σ^a.val • i) = f (σ^b.val • i)) : a = b := by
    have ht : f (σ^(b.val-a.val) • i) = f i := by
      apply backward F (σ^a.val)
      rw [← mul_smul,← pow_add,Nat.add_sub_of_le hab]
      exact h.symm
    have hdiv : minimalPeriod g i ∣ 2*(b.val-a.val) := by
      rw [hper,two_mul,pow_add,mul_smul]
      exact flip F ht
    rw [he'] at hdiv
    apply Fin.ext
    change a.val ≤ b.val at hab
    by_contra hh
    have := Nat.le_of_dvd (by omega : 0 < 2*(b.val-a.val)) hdiv
    omega
  intro a b hab
  exact (le_total a b).elim (fun h => small a b h hab) (fun h => (small b a h hab.symm).symm)

set_option maxRecDepth 4000 in
def steps (σ τ : I) (i : A) : Fin K ⊕ Fin K → A :=
  Sum.elim (fun k => σ^k.val • i) (fun k => σ^k.val • τ • i)

set_option maxRecDepth 4000 in
lemma two_runs (hK : K = 2^d) (hc : ∀ i, f (σ^K • i) = f i)
    (hi : σ^K • i ≠ i) (hj : σ^K • τ • i = τ • i) :
    Injective (f ∘ steps (K := K) σ τ i) := by
  have hd := distinct F hK hc hi
  have move (k : Fin K) (a : A) :
      σ^K • σ^k.val • a = σ^k.val • σ^K • a := by
    rw [← mul_smul,← mul_smul,← pow_add,← pow_add,add_comm]
  have hne (k l : Fin K) : f (σ^k.val • i) ≠ f (σ^l.val • τ • i) := by
    intro he
    have h' := same F hc he (by rw [move,hj])
    rw [move] at h'
    exact hi (MulAction.injective _ h')
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (hd h)
  · exact (hne a b h).elim
  · exact (hne b a h.symm).elim
  · change f (σ^a.val • τ • i) = f (σ^b.val • τ • i) at h
    rw [F.commute,F.commute (σ^b.val)] at h
    exact congrArg Sum.inr (hd (backward F τ h))
end SunPairs
end

/- Fill -/
section
namespace SunPairs
open Finset MulAction Function
open scoped Classical
variable {A B I : Type} [Group I] [MulAction I A] {K d : ℕ}
  {f : A → B} (F : Labels I f) {σ τ : I} {i j : A}

set_option maxRecDepth 4000 in
lemma on_run (k : Fin K ⊕ Fin K) : ∃ ρ : I, ∀ i : A, steps σ τ i k = ρ • i := by
  cases k with
  | inl k => exact ⟨σ^k.val,fun _ => rfl⟩
  | inr k => exact ⟨σ^k.val*τ,fun _ => (mul_smul ..).symm⟩

set_option maxRecDepth 4000 in
def Bound (I : Type) [Group I] [MulAction I A] (f : A → B) (i : A) (n : ℕ) :=
  ∃ S : Finset B, S.card ≤ n ∧ ∀ ρ : I, f (ρ • i) ∈ S

set_option maxRecDepth 4000 in
lemma Bound.move {r : ℕ} (h : Bound I f i r) (τ : I) : Bound I f (τ • i) r := by
  obtain ⟨S,hS,h'⟩ := h
  exact ⟨S,hS,fun ρ => by rw [← mul_smul];exact h' _⟩

include F in
set_option maxRecDepth 4000 in
lemma fill (hK : K = 2^d) (hc : ∀ i, f (σ^K • i) = f i)
    (hi : σ^K • i ≠ i) (hj : σ^K • τ • i = τ • i)
    {r : ℕ} (hb : Bound I f i r) :
    2*K ≤ r ∧ (r ≤ 2*K → ∀ ρ : I, ∃ k : Fin K ⊕ Fin K, f (ρ • i) = f (steps σ τ i k)) := by
  obtain ⟨S,hS,h'⟩ := hb
  let U := univ.image (f ∘ steps (K := K) σ τ i)
  have hcard : U.card = 2*K := by
    unfold U
    rw [card_image_of_injective _ (two_runs F hK hc hi hj),card_univ,
      Fintype.card_sum,Fintype.card_fin,two_mul]
  have hs : U ⊆ S := by
    intro y hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    obtain ⟨ρ,hρ⟩ := on_run (σ := σ) (τ := τ) (A := A) k
    simp only [comp_apply,hρ,h']
  refine ⟨hcard ▸ (card_le_card hs).trans hS,?_⟩
  intro hr ρ
  have hmem := h' ρ
  rw [← eq_of_subset_of_card_le hs (by omega)] at hmem
  obtain ⟨k,_,hk⟩ := mem_image.mp hmem
  exact ⟨k,hk.symm⟩
variable {R T : Type} [CommRing R] [IsDomain R] [MulSemiringAction I R] [Fintype T]

set_option maxRecDepth 4000 in
noncomputable def diff (x : A → R) (a b : T → A) : R :=
  ∏ k : T, (x (a k) - x (b k))

include F in
set_option maxRecDepth 4000 in
lemma stable (x : A → R) (he : ∀ (ρ : I) i, x (ρ • i) = ρ • x i)
    {a b : T → A} (hin : Injective (f ∘ a)) (hp : ∀ k, f (b k) = f (a k))
    (hn : ∀ k, b k ≠ a k) (hs : ∀ (ρ : I) k, ∃ l, f (ρ • a k) = f (a l)) (ρ : I) :
    ρ • diff x a b = diff x a b ∨ ρ • diff x a b = -diff x a b := by
  choose p h using hs ρ
  have hpi : Injective p := by
    intro j k hj
    apply hin
    apply backward F ρ
    rw [h,h,hj]
  let e := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpi,rfl⟩)
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  unfold diff
  rw [smul_prod',← prod_pow,← prod_pow]
  refine Fintype.prod_equiv e _ _ fun k => ?_
  rw [smul_sub,← he,← he]
  change _ = (x (a (p k)) - x (b (p k))) ^ 2
  have h1 := h k
  have h2 := (F.eqv ρ (hp k)).trans h1
  have hne := (MulAction.injective ρ).ne (hn k)
  by_cases ht : ρ • a k = a (p k)
  · rw [ht,F.pair h2 (hp _) (ht ▸ hne) (hn _)]
  have h3 := F.pair h1 (hp _) ht (hn _)
  have h4 : ρ • b k = a (p k) := by_contra fun hh =>
    hne ((F.pair h2 (hp _) hh (hn _)).trans h3.symm)
  rw [h3,h4]
  ring
end SunPairs
end

/- Turn -/
section
namespace SunPairs
open Finset MulAction Function
open scoped Classical
variable {A I B R : Type} [Group I] [MulAction I A] {K d : ℕ} {σ τ : I}
  [CommRing R] [IsDomain R] [MulSemiringAction I R]

omit [IsDomain R] in
set_option maxRecDepth 4000 in
lemma rotate {x : A → R} (he : ∀ (ρ : I) i, x (ρ • i) = ρ • x i)
    (i j : A) (hK : 0 < K) :
    σ • (∏ k : Fin K, (x (σ^k.val • i) - x (σ^k.val • j))) =
      (∏ k : Fin (K-1), (x (σ^(k.val+1) • i) - x (σ^(k.val+1) • j))) *
        (x (σ^K • i) - x (σ^K • j)) := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [smul_prod',Fin.prod_univ_castSucc]
  simp only [smul_sub,← he,← mul_smul,← pow_succ',Fin.val_castSucc,Fin.val_last]
  rfl

omit [IsDomain R] [MulSemiringAction I R] in
set_option maxRecDepth 4000 in
lemma start (x : A → R) (i j : A) (σ : I) (hK : 0 < K) :
    (∏ k : Fin K, (x (σ^k.val • i) - x (σ^k.val • j))) =
      (∏ k : Fin (K-1), (x (σ^(k.val+1) • i) - x (σ^(k.val+1) • j))) *
        (x i - x j) := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [Fin.prod_univ_succ,mul_comm]
  simp
variable {f : A → B} (F : Labels I f) {i : A}

include F
omit [IsDomain R] in
set_option maxRecDepth 4000 in
lemma change_sign {x : A → R} (he : ∀ (ρ : I) i, x (ρ • i) = ρ • x i)
    (hK : 0 < K) (hc : ∀ i, f (σ^K • i) = f i)
    (hj : σ^K • τ • i = τ • i) :
    σ • diff x (steps (K := K) σ τ i) (steps σ τ (σ^K • i)) =
      -diff x (steps (K := K) σ τ i) (steps σ τ (σ^K • i)) := by
  have h1 := flip F (hc i)
  have h2 := same F hc (F.eqv τ (hc i)) hj
  unfold diff
  rw [Fintype.prod_sum_type,smul_mul']
  simp only [steps,Sum.elim_inl,Sum.elim_inr]
  rw [rotate he _ _ hK,rotate he _ _ hK,start _ _ _ _ hK,start _ _ _ _ hK,h1,h2,hj]
  ring

set_option maxRecDepth 4000 in
lemma witness {x : A → R} (he : ∀ (ρ : I) i, x (ρ • i) = ρ • x i)
    (hK : K = 2^d) (hc : ∀ i, f (σ^K • i) = f i)
    (hi : σ^K • i ≠ i) (hj : σ^K • τ • i = τ • i) (hb : Bound I f i (2*K)) :
    ∃ a b : Fin K ⊕ Fin K → A,
      (∀ k, ∃ ρ : I, a k = ρ • i) ∧ (∀ k, f (b k) = f (a k)) ∧ (∀ k, b k ≠ a k) ∧
      (∀ ρ : I, ρ • diff x a b = diff x a b ∨ ρ • diff x a b = -diff x a b) ∧
      σ • diff x a b = -diff x a b := by
  let a := steps (K := K) σ τ i
  let b := steps (K := K) σ τ (σ^K • i)
  have hr (k : Fin K ⊕ Fin K) := on_run (σ := σ) (τ := τ) (A := A) k
  have ha (k) : ∃ ρ : I, a k = ρ • i := by
    obtain ⟨ρ,hρ⟩ := hr k
    exact ⟨ρ,hρ i⟩
  have hp (k) : f (b k) = f (a k) := by
    obtain ⟨ρ,hρ⟩ := hr k
    unfold a b
    rw [hρ,hρ]
    exact F.eqv ρ (hc _)
  have hn (k) : b k ≠ a k := by
    obtain ⟨ρ,hρ⟩ := hr k
    unfold a b
    rw [hρ,hρ]
    exact (MulAction.injective _).ne hi
  refine ⟨a,b,ha,hp,hn,stable F x he (two_runs F hK hc hi hj) hp hn ?_,
    change_sign F he (by rw [hK];positivity) hc hj⟩
  intro ρ k
  obtain ⟨γ,hγ⟩ := ha k
  rw [hγ,← mul_smul]
  exact (fill F hK hc hi hj hb).2 le_rfl _
end SunPairs
end

/- Kernel -/
section
namespace SunPairs
open SunNewton SunTower NumberField SunQuart Finset MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]

set_option maxRecDepth 4000 in
def Kernel (Q : Ideal (𝓞 L)) (σ : Q.inertia Gal(L/ℚ)) :=
  ∀ y : 𝓞 L, Eigen Q y → ∀ k, Exact Q y (k*Q.ramificationIdx ℤ) → σ.val • y = y

set_option maxRecDepth 4000 in
def Half (Q : Ideal (𝓞 L)) (y : 𝓞 L) :=
  Eigen Q y ∧ ∃ d, Exact Q y d ∧ ¬Q.ramificationIdx ℤ ∣ d

set_option maxRecDepth 4000 in
lemma distinguish {A : Type} (S : Finset A) (z : A → 𝓞 L)
    (hv : ∀ i ∈ S, ∃ k, Exact Q (z i) (k*Q.ramificationIdx ℤ)) (hz : ∀ i ∈ S, Eigen Q (z i))
    {d : ℕ} {y : 𝓞 L} (he : Exact Q y d) (hd : ¬Q.ramificationIdx ℤ ∣ d)
    (hy : Eigen Q y) :
    ∃ σ : Q.inertia Gal(L/ℚ), σ.val • y ≠ y ∧ ∀ i ∈ S, σ.val • z i = z i := by
  induction S using Finset.induction_on generalizing d y with
  | empty =>
    by_contra! h
    apply hd (fixed_dvd 2 Q _ he)
    intro σ
    by_contra hh
    simpa using h σ hh
  | @insert i S hi ih =>
    have hz' := hz i (mem_insert_self i _)
    obtain ⟨k,ht⟩ := hv i (mem_insert_self i _)
    have hv0 (j) (hj : j ∈ S) := hv j (mem_insert_of_mem hj)
    have hz0 (j) (hj : j ∈ S) := hz j (mem_insert_of_mem hj)
    obtain ⟨σ,hσ,hσ'⟩ := ih hv0 hz0 he hd hy
    by_cases hs : σ.val • z i = z i
    · exact ⟨σ,hσ,by simpa only [forall_mem_insert] using And.intro hs hσ'⟩
    have hp : Eigen Q (y*z i) := by
      intro τ
      rw [smul_mul']
      rcases hy τ with h|h <;> rcases hz' τ with h'|h' <;> simp [h,h']
    obtain ⟨τ,hτ,hτ'⟩ := ih hv0 hz0 (he.mul ht (over_ne 2 Q))
      (fun h => hd (by simpa using Nat.dvd_sub h (dvd_mul_left (Q.ramificationIdx ℤ) k))) hp
    by_cases ht' : τ.val • z i = z i
    · refine ⟨τ,fun h => hτ (by rw [smul_mul',h,ht']),?_⟩
      simpa only [forall_mem_insert] using And.intro ht' hτ'
    have hty : τ.val • y = y := (hy τ).resolve_right (fun h =>
      hτ (by rw [smul_mul',h,(hz' τ).resolve_left ht',neg_mul_neg]))
    refine ⟨σ*τ,?_,?_⟩
    · rw [Subgroup.coe_mul,mul_smul,hty];exact hσ
    rw [forall_mem_insert]
    constructor
    · rw [Subgroup.coe_mul,mul_smul,(hz' τ).resolve_left ht',smul_neg,
        (hz' σ).resolve_left hs,neg_neg]
    intro j hj
    rw [Subgroup.coe_mul,mul_smul,hτ' j hj,hσ' j hj]

set_option maxRecDepth 4000 in
lemma select {y : 𝓞 L} (hy : Half Q y) :
    ∃ σ : Q.inertia Gal(L/ℚ), Kernel Q σ ∧ σ.val • y ≠ y := by
  obtain ⟨hy',d,he,hd⟩ := hy
  by_contra! h
  let I := Q.inertia Gal(L/ℚ)
  let S := univ.filter fun σ : I => σ.val • y ≠ y
  have ht (σ : I) (hs : σ ∈ S) :
      ∃ z : 𝓞 L, Eigen Q z ∧ (∃ k, Exact Q z (k*Q.ramificationIdx ℤ)) ∧ σ.val • z ≠ z := by
    have hk : ¬ Kernel Q σ := fun hh => (mem_filter.mp hs).2 (h σ hh)
    unfold Kernel at hk
    push Not at hk
    obtain ⟨z,hz,k,hk,hne⟩ := hk
    exact ⟨z,hz,⟨k,hk⟩,hne⟩
  choose! z hz hv hn using ht
  obtain ⟨σ,hs,hσ⟩ := distinguish S z hv hz he hd hy'
  have hm : σ ∈ S := mem_filter.mpr ⟨mem_univ _,hs⟩
  exact hn σ hm (hσ σ hm)

set_option maxRecDepth 4000 in
lemma select_two {y z : 𝓞 L} (hy : Half Q y) (hz : Half Q z) :
    ∃ σ : Q.inertia Gal(L/ℚ), Kernel Q σ ∧ σ.val • y ≠ y ∧ σ.val • z ≠ z := by
  obtain ⟨σ,hσ,hsy⟩ := select hy
  obtain ⟨τ,hτ,htz⟩ := select hz
  by_cases hs : σ.val • z = z
  · by_cases ht : τ.val • y = y
    · refine ⟨τ*σ,?_,?_,?_⟩
      · intro v hv k hk
        rw [Subgroup.coe_mul,mul_smul,hσ v hv k hk,hτ v hv k hk]
      · rw [Subgroup.coe_mul,mul_smul]
        exact fun h => hsy (MulAction.injective τ.val (h.trans ht.symm))
      rw [Subgroup.coe_mul,mul_smul,hs]
      exact htz
    exact ⟨τ,hτ,ht,htz⟩
  exact ⟨σ,hσ,hsy,hs⟩
end SunPairs
end

/- Cancel -/
section
namespace SunPairs
open SunNewton SunTower NumberField SunQuart Finset MulAction
open scoped Classical
variable {L A B : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
    [MulAction Gal(L/ℚ) A] {K d : ℕ} {f : A → B} {x : A → 𝓞 L}

set_option maxRecDepth 4000 in
def Outside (Q : Ideal (𝓞 L)) (x : A → 𝓞 L) (f : A → B) (K : ℕ) (i : A) :=
  Bound (Q.inertia Gal(L/ℚ)) f i K ∨
    Bound (Q.inertia Gal(L/ℚ)) f i (2*K) ∧
    ∀ (ρ : Q.inertia Gal(L/ℚ)) j, f j = f (ρ • i) → j ≠ ρ • i →
      Exact Q (x (ρ • i) - x j) (Q.ramificationIdx ℤ)

omit [IsGalois ℚ L] [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] in
set_option maxRecDepth 4000 in
lemma Outside.move {i : A} (h : Outside Q x f K i) (τ : Q.inertia Gal(L/ℚ)) :
    Outside Q x f K (τ • i) := by
  rcases h with h|⟨h,h'⟩
  · exact Or.inl (h.move τ)
  exact Or.inr ⟨h.move τ,fun ρ j => by rw [← mul_smul];exact h' _ j⟩

set_option maxHeartbeats 900000 in
omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma cancel (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (F : Labels (Q.inertia Gal(L/ℚ)) f)
    (hK : K = 2^d) {σ : Q.inertia Gal(L/ℚ)} (hk : Kernel Q σ)
    (hc : ∀ i, f (σ^K • i) = f i)
    (τ : Q.inertia Gal(L/ℚ)) (i : A) (hi : Outside Q x f K i) :
    τ • σ^K • i = σ^K • τ • i := by
  have same_flip (γ : Q.inertia Gal(L/ℚ)) (j : A) (h : Outside Q x f K j)
      (h1 : σ^K • j ≠ j) (h2 : σ^K • γ • j = γ • j) : False := by
    rcases h with h|⟨h,h'⟩
    · have := (fill F hK hc h1 h2 h).1
      have hk' : 0 < K := by rw [hK];positivity
      omega
    obtain ⟨a,b,ha,hf,hn,hz,hs⟩ := witness F
      (fun (ρ : Q.inertia Gal(L/ℚ)) j => he ρ.val j) hK hc h1 h2 h
    let e := Q.ramificationIdx ℤ
    have ht (k) : Exact Q (x (a k)-x (b k)) e := by
      obtain ⟨ρ,hρ⟩ := ha k
      rw [hρ]
      exact h' ρ _ (hρ ▸ hf k) (hρ ▸ hn k)
    have hd := exact_prod (over_ne 2 Q) _ (fun _ => e) ht univ
    rw [sum_const,smul_eq_mul] at hd
    have hfixed := hk (diff x a b) hz _ hd
    have hh : diff x a b = -diff x a b := hfixed.symm.trans hs
    have hz : (2 : 𝓞 L) * diff x a b = 0 := by rw [two_mul,add_eq_zero_iff_eq_neg];exact hh
    exact hd.nz ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  by_contra hn
  rcases either_way F hc hn with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact same_flip τ i hi h1 h2
  exact same_flip τ⁻¹ (τ • i) (hi.move τ) h1 (by simpa using h2)
end SunPairs
end

/- Representative -/
section
namespace SunPairs
open SunSpiral Equiv Equiv.Perm Finset Matrix MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] {q e h w : ℕ}

set_option maxHeartbeats 800000 in
omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma representative (he : Q.ramificationIdx ℤ = e) (hpos : 0 < e)
    (hq : Even q) (hw : q*w = e)
    (r : Fin q → 𝓞 L)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin q))
    (hπ : ∀ σ i, r (π σ i) = σ.val • r i)
    (hd : ∀ i, Exact Q (∏ j ∈ ({i}ᶜ : Finset (Fin q)), (r i - r j)) (h*e+w)) :
    ∃ y : 𝓞 L, Half Q y ∧ ∀ σ, σ.val • y ≠ y → sign (π σ) ≠ 1 := by
  let V := vandermonde r
  have transform (σ : Q.inertia Gal(L/ℚ)) :
      σ.val • V.det = ((sign (π σ) : ℤ) : 𝓞 L) * V.det := by
    let F := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val
    have hmat : V.map F = V.submatrix (π σ) id := by
      ext i j
      simp only [V,Matrix.map_apply,vandermonde_apply,submatrix_apply,id_eq,hπ,map_pow]
      rfl
    change F V.det = _
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    rw [hmat,det_permute]
  refine ⟨V.det,⟨?_,?_⟩,?_⟩
  · intro σ
    rw [transform]
    rcases Int.units_eq_one_or (sign (π σ)) with hs|hs <;> simp [hs]
  case refine_3 =>
    intro σ hn hs
    apply hn
    rw [transform,hs]
    simp
  have h0 := over_ne 2 Q
  have hp := exact_prod h0 _ (fun _ => h*e+w) hd univ
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hp
  have hu : (-1:𝓞 L) ∉ Q := fun h' => (Ideal.IsPrime.ne_top (I := Q) inferInstance)
    ((Ideal.eq_top_iff_one _).mpr (by simpa using Q.neg_mem h'))
  have hs := ((unit hu).pow h0 (q*(q-1)/2)).mul hp h0
  rw [← square,mul_zero,zero_add] at hs
  have hn : V.det ≠ 0 := fun h' => hs.nz (by change V.det^2 = _;simp [h'])
  have hx := exact_ord Q hn
  refine ⟨_,hx,?_⟩
  intro hdiv
  rw [he] at hdiv
  obtain ⟨b,hb⟩ := hdiv
  have heq := hs.unique (hx.pow h0 2)
  rw [mul_add,hw,hb] at heq
  obtain ⟨k,hk⟩ := hq
  have heq' : (q*h+1)*e = (2*b)*e := by
    rw [add_mul,one_mul,mul_assoc,heq]
    ring
  have ht := Nat.eq_of_mul_eq_mul_right hpos heq'
  rw [hk,add_mul] at ht
  omega
variable {A : Type} [Fintype A]
    [MulAction Gal(L/ℚ) A] {n : ℕ}

set_option maxHeartbeats 1000000 in
omit [IsGalois ℚ L] in
set_option maxRecDepth 4000 in
lemma layer_rep (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (ha : ((n+2)*(n+2-1)).factorization 2 = h+1) (hh : 0 < h)
    (heq : Q.ramificationIdx ℤ = e) (hpos : 0 < e) (hxi : ∀ i, x i ∉ Q)
    (f : Fin (2^h) → A) (hinj : Function.Injective f)
    (hf : ∀ i, i ∈ Set.range f ↔ 2^h*ord Q (1-x i) = e)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin (2^h))) (hπ : ∀ σ i, f (π σ i) = σ • f i) :
    ∃ y : 𝓞 L, Half Q y ∧ ∀ σ, σ.val • y ≠ y → sign (π σ) ≠ 1 := by
  let o : Fin (2^h) := ⟨0,by positivity⟩
  let w := ord Q (1-x (f o))
  have hw : 2^h*w = e := (hf _).mp ⟨o,rfl⟩
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left (hw.symm ▸ hpos)
  have hqi : 0 < 2^h := by positivity
  have hiff (i : A) : i ∈ Set.range f ↔ ord Q (1-x i) = w := by
    rw [hf,← hw,mul_right_inj' hqi.ne']
  apply representative (h := h) heq hpos (even_iff_two_dvd.mpr (dvd_pow_self _ hh.ne'))
    hw (fun i => x (f i)) π (fun σ i => by rw [hπ];exact he σ.val _)
  intro i
  have hi : Exact Q (1-x (f i)) w := by
    rw [← (hiff _).mp ⟨i,rfl⟩]
    exact exact_ord Q (sub_ne_zero.mpr (hu _).symm)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hlt : 2^l*w < e := by
    rw [← hw,pow_succ,mul_right_comm]
    have : 0 < 2^l*w := by positivity
    omega
  obtain ⟨B,_,hB,ht,_,_,hval⟩ := SunQuart.ball hc x hx hu hr ha
    (by omega : l < l+1+1) heq (f i) hi (hxi _) hlt
  have heB : B = univ.image f := eq_of_subset_of_card_le (fun j hj => by
    obtain ⟨t,rfl⟩ := (hiff j).mpr (hval j hj)
    exact mem_image_of_mem _ (mem_univ t))
    (by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin,hB])
  rw [heB] at ht
  have hp : (∏ j ∈ ({i}ᶜ : Finset _), (x (f i) - x (f j))) =
      ∏ j ∈ (univ.image f).erase (f i), (x (f i)-x j) := by
    refine prod_bij (fun j _ => f j) ?_ (fun _ _ _ _ h => hinj h) ?_ (fun _ _ => rfl)
    · intro j hj
      exact mem_erase.mpr ⟨hinj.ne (by simpa using hj),mem_image_of_mem _ (mem_univ _)⟩
    intro j hj
    obtain ⟨hj',hm⟩ := mem_erase.mp hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hm
    exact ⟨k,by simpa using (show k ≠ i from fun h => hj' (congrArg f h)),rfl⟩
  rwa [hp]
end SunPairs
end

