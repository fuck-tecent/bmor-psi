import Mathlib

namespace PollackHelper

private lemma ideal_sq_sup_eq_top {R : Type} [CommRing R] {I J : Ideal R}
    (h : I ⊔ J = ⊤) : I ^ 2 ⊔ J = ⊤ := by
  have h1 : (1 : R) ∈ I ⊔ J := by rw [h]; trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨a, ha, b, hb, hab⟩
  rw [eq_top_iff]
  intro x _
  have h1' : (1 : R) = a ^ 2 + (2 * a * b + b ^ 2) := by
    calc (1 : R) = 1 ^ 2 := by ring
      _ = (a + b) ^ 2 := by rw [hab]
      _ = a ^ 2 + (2 * a * b + b ^ 2) := by ring
  have hx : x = x * a ^ 2 + x * (2 * a * b + b ^ 2) := by
    calc x = x * 1 := (mul_one x).symm
      _ = x * (a ^ 2 + (2 * a * b + b ^ 2)) := by rw [← h1']
      _ = x * a ^ 2 + x * (2 * a * b + b ^ 2) := by ring
  rw [hx]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [sq, sq]
    exact Ideal.mul_mem_left _ x (Ideal.mul_mem_mul ha ha)
  · have h2ab : 2 * a * b ∈ J := by
      have := Ideal.mul_mem_left J (2 * a) hb
      simpa [mul_assoc] using this
    have hb2 : b ^ 2 ∈ J := by
      rw [sq]; exact Ideal.mul_mem_left J b hb
    exact Ideal.mul_mem_left J x (J.add_mem h2ab hb2)

private lemma ideal_sq_sup_sq_eq_top {R : Type} [CommRing R] {I J : Ideal R}
    (h : I ⊔ J = ⊤) : I ^ 2 ⊔ J ^ 2 = ⊤ := by
  have h1 := ideal_sq_sup_eq_top h
  rw [sup_comm] at h1
  have h2 := ideal_sq_sup_eq_top h1
  rwa [sup_comm] at h2

private lemma sup_span_eq_top_of_not_mem {R : Type} [CommRing R] {P : Ideal R}
    (hP : P.IsMaximal) {a : R} (ha : a ∉ P) : P ⊔ Ideal.span {a} = ⊤ := by
  by_contra hne
  have hEq : P = P ⊔ Ideal.span {a} := hP.eq_of_le hne le_sup_left
  exact ha (hEq.symm ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton a)))

private lemma maximal_sup_eq_top {R : Type} [CommRing R] {P Q : Ideal R}
    (hP : P.IsMaximal) (hQ : Q.IsMaximal) (hPQ : P ≠ Q) : P ⊔ Q = ⊤ := by
  by_contra hne
  have h1 : P = P ⊔ Q := hP.eq_of_le hne le_sup_left
  have h2 : Q = P ⊔ Q := hQ.eq_of_le hne le_sup_right
  exact hPQ (h1.trans h2.symm)

private lemma crt_two {R : Type} [CommRing R] {I J : Ideal R} (hIJ : I ⊔ J = ⊤) (r s : R) :
    ∃ x : R, x - r ∈ I ∧ x - s ∈ J := by
  have h1 : (1 : R) ∈ I ⊔ J := by rw [hIJ]; trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨a, ha, b, hb, hab⟩
  refine ⟨r * b + s * a, ?_, ?_⟩
  · have : r * b + s * a - r = (s - r) * a := by
      calc r * b + s * a - r = r * (b - 1) + s * a := by ring
        _ = r * (-a) + s * a := by rw [show b - 1 = -a by linear_combination hab]
        _ = (s - r) * a := by ring
    rw [this]; exact Ideal.mul_mem_left I (s - r) ha
  · have : r * b + s * a - s = (r - s) * b := by
      calc r * b + s * a - s = r * b + s * (a - 1) := by ring
        _ = r * b + s * (-b) := by rw [show a - 1 = -b by linear_combination hab]
        _ = (r - s) * b := by ring
    rw [this]; exact Ideal.mul_mem_left J (r - s) hb

private lemma sup_inf_of_sup_eq_top {R : Type} [CommRing R] {I J K : Ideal R}
    (hIJ : I ⊔ J = ⊤) (hIK : I ⊔ K = ⊤) : I ⊔ (J ⊓ K) = ⊤ := by
  have h1 : (1 : R) ∈ I ⊔ J := by rw [hIJ]; trivial
  have h2 : (1 : R) ∈ I ⊔ K := by rw [hIK]; trivial
  rw [Submodule.mem_sup] at h1 h2
  rcases h1 with ⟨a1, ha1, b1, hb1, hab1⟩
  rcases h2 with ⟨a2, ha2, b2, hb2, hab2⟩
  rw [eq_top_iff]
  intro x _
  have hprod : (1 : R) = (a1 + b1 * a2) + b1 * b2 := by
    calc (1 : R) = (a1 + b1) * (a2 + b2) := by rw [hab1, hab2, mul_one]
      _ = a1 * (a2 + b2) + b1 * a2 + b1 * b2 := by ring
      _ = a1 * 1 + b1 * a2 + b1 * b2 := by rw [hab2]
      _ = (a1 + b1 * a2) + b1 * b2 := by ring
  have hx : x = x * (a1 + b1 * a2) + x * (b1 * b2) := by
    calc x = x * 1 := (mul_one x).symm
      _ = x * ((a1 + b1 * a2) + b1 * b2) := by rw [← hprod]
      _ = x * (a1 + b1 * a2) + x * (b1 * b2) := by ring
  rw [hx]
  refine Submodule.add_mem_sup ?_ ?_
  · exact Ideal.mul_mem_left I x (I.add_mem ha1 (Ideal.mul_mem_left I b1 ha2))
  · exact Ideal.mem_inf.mpr ⟨Ideal.mul_mem_left J x (Ideal.mul_mem_right b2 J hb1),
      Ideal.mul_mem_left K x (Ideal.mul_mem_left K b1 hb2)⟩

private lemma crt_three {R : Type} [CommRing R] {I J K : Ideal R}
    (hIJ : I ⊔ J = ⊤) (hIK : I ⊔ K = ⊤) (hJK : J ⊔ K = ⊤) (r s t : R) :
    ∃ x : R, x - r ∈ I ∧ x - s ∈ J ∧ x - t ∈ K := by
  obtain ⟨u, huI, huJ⟩ := crt_two hIJ r s
  have hK : K ⊔ (I ⊓ J) = ⊤ := sup_inf_of_sup_eq_top (by rwa [sup_comm]) (by rwa [sup_comm])
  obtain ⟨x, hxK, hxIJ⟩ := crt_two hK t u
  rw [Ideal.mem_inf] at hxIJ
  refine ⟨x, ?_, ?_, hxK⟩
  · have : x - r = (x - u) + (u - r) := by ring
    rw [this]; exact I.add_mem hxIJ.1 huI
  · have : x - s = (x - u) + (u - s) := by ring
    rw [this]; exact J.add_mem hxIJ.2 huJ

private lemma crt_four {R : Type} [CommRing R] {I J K L : Ideal R}
    (hIJ : I ⊔ J = ⊤) (hIK : I ⊔ K = ⊤) (hIL : I ⊔ L = ⊤)
    (hJK : J ⊔ K = ⊤) (hJL : J ⊔ L = ⊤) (hKL : K ⊔ L = ⊤) (r s t u : R) :
    ∃ x : R, x - r ∈ I ∧ x - s ∈ J ∧ x - t ∈ K ∧ x - u ∈ L := by
  obtain ⟨y, hyI, hyJ, hyK⟩ := crt_three hIJ hIK hJK r s t
  have hLIJ : L ⊔ (I ⊓ J) = ⊤ := sup_inf_of_sup_eq_top (by rwa [sup_comm]) (by rwa [sup_comm])
  have hLIJK : L ⊔ ((I ⊓ J) ⊓ K) = ⊤ := sup_inf_of_sup_eq_top hLIJ (by rwa [sup_comm])
  obtain ⟨x, hxL, hxIJK⟩ := crt_two hLIJK u y
  rw [Ideal.mem_inf, Ideal.mem_inf] at hxIJK
  refine ⟨x, ?_, ?_, ?_, hxL⟩
  · have : x - r = (x - y) + (y - r) := by ring
    rw [this]; exact I.add_mem hxIJK.1.1 hyI
  · have : x - s = (x - y) + (y - s) := by ring
    rw [this]; exact J.add_mem hxIJK.1.2 hyJ
  · have : x - t = (x - y) + (y - t) := by ring
    rw [this]; exact K.add_mem hxIJK.2 hyK

private lemma exists_mem_not_mem_sq {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {P Q : Ideal R} (hP : P.IsMaximal) (hQ : Q.IsMaximal) (hPQ : P ≠ Q) :
    ∃ t : R, t ∈ P ∧ t ∉ P ^ 2 := by
  have hPne : P ≠ ⊥ := by
    intro hbot
    subst hbot
    have hle : (⊥ : Ideal R) ≤ Q := bot_le
    exact hPQ (hP.eq_of_le hQ.ne_top hle)
  by_contra h
  push Not at h
  have hPle : P ≤ P ^ 2 := fun x hx => h x hx
  have hsmul : P ≤ P • P := by simpa [smul_eq_mul, sq] using hPle
  obtain ⟨r, hr1, hrP⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul P P (IsNoetherian.noetherian P) hsmul
  have hex : ∃ x ∈ P, x ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hPne
    rw [eq_bot_iff]
    exact fun x hx => h0 x hx
  obtain ⟨x, hxP, hx0⟩ := hex
  have hrx : r * x = 0 := by
    have := hrP x hxP
    simpa [smul_eq_mul] using this
  have hr0 : r = 0 := (mul_eq_zero.mp hrx).resolve_right hx0
  rw [hr0, zero_sub] at hr1
  have h1P : (1 : R) ∈ P := by simpa using P.neg_mem hr1
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)

private lemma exists_infinitely_many_ge_three_residue {R : Type} [CommRing R] [IsNoetherianRing R]
    (m : ℕ → Ideal R) (hm : ∀ k, (m k).IsMaximal) (hinj : Function.Injective m) :
    Set.Infinite {k : ℕ | ∃ x : R, x ∉ m k ∧ x - 1 ∉ m k} := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hbdd : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ x : R, x ∈ m k ∨ x - 1 ∈ m k := by
    by_cases hne : {k : ℕ | ∃ x : R, x ∉ m k ∧ x - 1 ∉ m k}.Nonempty
    · obtain ⟨M, hM⟩ := hfin.bddAbove
      refine ⟨M + 1, fun k hk x => ?_⟩
      by_contra hnx
      push Not at hnx
      have hle : k ≤ M := hM ⟨x, hnx.1, hnx.2⟩
      omega
    · refine ⟨0, fun k _ x => ?_⟩
      by_contra hnx
      push Not at hnx
      exact hne ⟨k, x, hnx.1, hnx.2⟩
  obtain ⟨N, hN⟩ := hbdd
  let I : Ideal R := ⨅ (k : {k : ℕ // N ≤ k}), m k.1
  let B := R ⧸ I
  let π : R →+* B := Ideal.Quotient.mk I
  have hbool : ∀ b : B, b * (b - 1) = 0 := by
    intro b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    change π x * (π x - 1) = 0
    rw [← map_one π, ← map_sub π, ← map_mul π, Ideal.Quotient.eq_zero_iff_mem]
    rw [Ideal.mem_iInf]
    intro k
    rcases hN k.1 k.2 x with hx | hx
    · exact Ideal.mul_mem_right (x - 1) (m k.1) hx
    · exact Ideal.mul_mem_left (m k.1) x hx
  have hprime_min : ∀ P : Ideal B, P.IsPrime → P ∈ minimalPrimes B := by
    intro P hP
    refine ⟨⟨hP, bot_le⟩, ?_⟩
    intro Q hQ hQP b hbP
    have h0 : b * (b - 1) ∈ Q := by rw [hbool b]; exact Q.zero_mem
    rcases hQ.1.mem_or_mem h0 with hbQ | hb1Q
    · exact hbQ
    · exfalso
      have hb1P : b - 1 ∈ P := hQP hb1Q
      have h1P : (1 : B) ∈ P := by
        have : (1 : B) = b - (b - 1) := by ring
        rw [this]; exact P.sub_mem hbP hb1P
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
  let f : {k : ℕ // N ≤ k} → Ideal B := fun k => Ideal.map π (m k.1)
  have hf_comap : ∀ k : {k : ℕ // N ≤ k}, Ideal.comap π (f k) = m k.1 := by
    intro k
    have hle : I ≤ m k.1 := iInf_le (fun j : {j : ℕ // N ≤ j} => m j.1) k
    have hker : Ideal.comap π ⊥ = I := by
      ext x
      change π x = 0 ↔ x ∈ I
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective, hker]
    exact sup_eq_left.mpr hle
  have hf_inj : Function.Injective f := by
    intro k1 k2 heq
    have h1 : m k1.1 = m k2.1 := by rw [← hf_comap k1, ← hf_comap k2, heq]
    exact Subtype.ext (hinj h1)
  have hf_min : ∀ k : {k : ℕ // N ≤ k}, f k ∈ minimalPrimes B := by
    intro k
    apply hprime_min
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : R) ∈ m k.1 := by
        rw [← hf_comap k]
        change π 1 ∈ f k
        rw [htop]; trivial
      exact (hm k.1).ne_top (Ideal.eq_top_of_isUnit_mem (m k.1) h1 isUnit_one)
    · intro a b hab
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hxy : x * y ∈ m k.1 := by
        rw [← hf_comap k]
        change π (x * y) ∈ f k
        rwa [map_mul]
      rcases (hm k.1).isPrime.mem_or_mem hxy with hx | hy
      · left; exact Ideal.mem_map_of_mem π hx
      · right; exact Ideal.mem_map_of_mem π hy
  have hfin_min : (minimalPrimes B).Finite := minimalPrimes.finite_of_isNoetherianRing B
  have : Finite (minimalPrimes B) := hfin_min.to_subtype
  have hfin_sub : Finite {k : ℕ // N ≤ k} :=
    Finite.of_injective (fun k => (⟨f k, hf_min k⟩ : minimalPrimes B))
      (fun k1 k2 h => hf_inj (congr_arg Subtype.val h))
  have hinf_sub : Infinite {k : ℕ // N ≤ k} :=
    Infinite.of_injective (fun n : ℕ => (⟨N + n, Nat.le_add_right N n⟩ : {k : ℕ // N ≤ k}))
      (fun a b h => by dsimp at h; have := congr_arg Subtype.val h; dsimp at this; omega)
  exact not_finite {k : ℕ // N ≤ k}

private lemma isPrimitive_of_coprime_coeffs {R : Type} [CommRing R] {g : Polynomial R}
    {i j : ℕ} (hcop : Ideal.span {g.coeff i} ⊔ Ideal.span {g.coeff j} = ⊤) :
    g.IsPrimitive := by
  intro r hr
  rcases hr with ⟨u, hu⟩
  have hi : r ∣ g.coeff i := ⟨u.coeff i, by rw [hu, Polynomial.coeff_C_mul]⟩
  have hj : r ∣ g.coeff j := ⟨u.coeff j, by rw [hu, Polynomial.coeff_C_mul]⟩
  have h1 : (1 : R) ∈ Ideal.span {g.coeff i} ⊔ Ideal.span {g.coeff j} := by rw [hcop]; trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨a, ha, b, hb, hab⟩
  rw [Ideal.mem_span_singleton] at ha hb
  have hr1 : r ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_trans hi ha) (dvd_trans hj hb)
  exact isUnit_of_dvd_one hr1

private lemma exists_split_of_coprime_lead {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (f : Polynomial R) (hf : 1 ≤ f.degree)
    (P Q : Ideal R) (hP : P.IsMaximal) (hQ : Q.IsMaximal) (hPQ : P ≠ Q)
    (bn cn : R) (hsum : bn + cn = f.leadingCoeff)
    (hbnP : bn ∉ P) (hbnQ : bn ∉ Q) (hcnP : cn ∉ P) (hcnQ : cn ∉ Q)
    (hcop : Ideal.span {bn} ⊔ Ideal.span {cn} = ⊤) :
    ∃ g h : Polynomial R, Irreducible g ∧ Irreducible h ∧
      g.degree = f.degree ∧ h.degree = f.degree ∧ f = g + h := by
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, Polynomial.degree_zero] at hf; exact not_lt_of_ge hf (by decide)
  set n := f.natDegree
  have hn_pos : 1 ≤ n := by
    rw [Polynomial.degree_eq_natDegree hf_ne] at hf
    exact WithBot.coe_le_coe.mp hf
  have hP_sup_Q : P ⊔ Q = ⊤ := maximal_sup_eq_top hP hQ hPQ
  have h1PQ : (1 : R) ∈ P ⊔ Q := by rw [hP_sup_Q]; trivial
  rw [Submodule.mem_sup] at h1PQ
  rcases h1PQ with ⟨p, hpP, q, hqQ, hpq⟩
  obtain ⟨tP, htP_mem, htP_nsq⟩ := exists_mem_not_mem_sq hP hQ hPQ
  obtain ⟨tQ, htQ_mem, htQ_nsq⟩ := exists_mem_not_mem_sq hQ hP hPQ.symm
  have hP2Q2 : P ^ 2 ⊔ Q ^ 2 = ⊤ := ideal_sq_sup_sq_eq_top hP_sup_Q
  have hP2bn : P ^ 2 ⊔ Ideal.span {bn} = ⊤ := ideal_sq_sup_eq_top (sup_span_eq_top_of_not_mem hP hbnP)
  have hP2cn : P ^ 2 ⊔ Ideal.span {cn} = ⊤ := ideal_sq_sup_eq_top (sup_span_eq_top_of_not_mem hP hcnP)
  have hQ2bn : Q ^ 2 ⊔ Ideal.span {bn} = ⊤ := ideal_sq_sup_eq_top (sup_span_eq_top_of_not_mem hQ hbnQ)
  have hQ2cn : Q ^ 2 ⊔ Ideal.span {cn} = ⊤ := ideal_sq_sup_eq_top (sup_span_eq_top_of_not_mem hQ hcnQ)
  obtain ⟨b0, hb0P2, hb0Q2, hb0bn, hb0cn⟩ :=
    crt_four hP2Q2 hP2bn hP2cn hQ2bn hQ2cn hcop tP (f.coeff 0 - tQ) 1 (f.coeff 0 - 1)
  set c0 := f.coeff 0 - b0
  have hb0_mem : b0 ∈ P := by
    have hsub : b0 - tP ∈ P := Ideal.pow_le_self (by norm_num) hb0P2
    have : b0 = (b0 - tP) + tP := by ring
    rw [this]; exact P.add_mem hsub htP_mem
  have hb0_nsq : b0 ∉ P ^ 2 := by
    intro hmem
    have : tP = b0 - (b0 - tP) := by ring
    rw [this] at htP_nsq
    exact htP_nsq ((P ^ 2).sub_mem hmem hb0P2)
  have hc0_sub : c0 - tQ ∈ Q ^ 2 := by
    have : c0 - tQ = -(b0 - (f.coeff 0 - tQ)) := by dsimp [c0]; ring
    rw [this]; exact (Q ^ 2).neg_mem hb0Q2
  have hc0_mem : c0 ∈ Q := by
    have hsub : c0 - tQ ∈ Q := Ideal.pow_le_self (by norm_num) hc0_sub
    have : c0 = (c0 - tQ) + tQ := by ring
    rw [this]; exact Q.add_mem hsub htQ_mem
  have hc0_nsq : c0 ∉ Q ^ 2 := by
    intro hmem
    have : tQ = c0 - (c0 - tQ) := by ring
    rw [this] at htQ_nsq
    exact htQ_nsq ((Q ^ 2).sub_mem hmem hc0_sub)
  have hcop_b : Ideal.span {bn} ⊔ Ideal.span {b0} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : R) = -(b0 - 1) + b0 := by ring
    have h1mem : (1 : R) ∈ Ideal.span {bn} ⊔ Ideal.span {b0} := by
      rw [h1]
      exact Submodule.add_mem_sup ((Ideal.span {bn}).neg_mem hb0bn)
        (Ideal.subset_span (Set.mem_singleton b0))
    simpa using Ideal.mul_mem_left _ x h1mem
  have hcop_c : Ideal.span {cn} ⊔ Ideal.span {c0} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hc01 : c0 - 1 ∈ Ideal.span {cn} := by
      have : c0 - 1 = -(b0 - (f.coeff 0 - 1)) := by dsimp [c0]; ring
      rw [this]; exact (Ideal.span {cn}).neg_mem hb0cn
    have h1 : (1 : R) = -(c0 - 1) + c0 := by ring
    have h1mem : (1 : R) ∈ Ideal.span {cn} ⊔ Ideal.span {c0} := by
      rw [h1]
      exact Submodule.add_mem_sup ((Ideal.span {cn}).neg_mem hc01)
        (Ideal.subset_span (Set.mem_singleton c0))
    simpa using Ideal.mul_mem_left _ x h1mem
  let g : Polynomial R :=
    Polynomial.C bn * Polynomial.X ^ n +
    (∑ i ∈ Finset.Ico 1 n, Polynomial.C (f.coeff i * p) * Polynomial.X ^ i) +
    Polynomial.C b0
  let h : Polynomial R := f - g
  have hbn_ne : bn ≠ 0 := fun h0 => hbnP (h0 ▸ P.zero_mem)
  have hcn_ne : cn ≠ 0 := fun h0 => hcnQ (h0 ▸ Q.zero_mem)
  have hg_coeff : ∀ k : ℕ, g.coeff k =
      if k = n then bn
      else if 1 ≤ k ∧ k < n then f.coeff k * p
      else if k = 0 then b0
      else 0 := by
    intro k
    simp only [g, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]
    have hcoeff_sum : (∑ i ∈ Finset.Ico 1 n, Polynomial.C (f.coeff i * p) * Polynomial.X ^ i).coeff k =
        ∑ i ∈ Finset.Ico 1 n, (Polynomial.C (f.coeff i * p) * Polynomial.X ^ i).coeff k := by
      simpa using map_sum (Polynomial.lcoeff R k) (fun i => Polynomial.C (f.coeff i * p) * Polynomial.X ^ i) (Finset.Ico 1 n)
    rw [hcoeff_sum]
    have hsum_k : (∑ i ∈ Finset.Ico 1 n, (Polynomial.C (f.coeff i * p) * Polynomial.X ^ i).coeff k) =
        if 1 ≤ k ∧ k < n then f.coeff k * p else 0 := by
      rw [Finset.sum_congr rfl (fun i _ => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow])]
      by_cases hk : k ∈ Finset.Ico 1 n
      · rw [Finset.sum_eq_single k]
        · simp [Finset.mem_Ico.mp hk]
        · intro i _ hik; simp [Ne.symm hik]
        · intro hnk; exact absurd hk hnk
      · rw [Finset.sum_eq_zero]
        · simp [Finset.mem_Ico.not.mp hk]
        · intro i hi
          have : k ≠ i := fun h => hk (h ▸ hi)
          simp [this]
    rw [hsum_k]
    by_cases hkn : k = n
    · subst hkn
      have hne0 : n ≠ 0 := by omega
      simp [hne0]
    · by_cases hkmid : 1 ≤ k ∧ k < n
      · have hne0 : k ≠ 0 := by omega
        simp [hkn, hkmid, hne0]
      · by_cases hk0 : k = 0
        · subst hk0
          simp [hkn, hkmid]
        · simp [hkn, hkmid, hk0]
  have hg_natDeg : g.natDegree = n := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hg_coeff k]
      have h1 : k ≠ n := by omega
      have h2 : ¬ (1 ≤ k ∧ k < n) := by omega
      have h3 : k ≠ 0 := by omega
      simp [h1, h2, h3]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hg_coeff n]
      simp [hbn_ne]
  have hg_ne : g ≠ 0 := by
    intro h0
    have := hg_coeff n
    rw [h0, Polynomial.coeff_zero] at this
    simp at this
    exact hbn_ne this.symm
  have hg_deg : g.degree = f.degree := by
    rw [Polynomial.degree_eq_natDegree hg_ne, Polynomial.degree_eq_natDegree hf_ne, hg_natDeg]
  have hg_lead : g.leadingCoeff = bn := by
    rw [Polynomial.leadingCoeff, hg_natDeg, hg_coeff n]
    simp
  have hg_c0 : g.coeff 0 = b0 := by
    rw [hg_coeff 0]
    have h0n : (0 : ℕ) ≠ n := by omega
    simp [h0n]
  have hh_coeff : ∀ k : ℕ, h.coeff k = f.coeff k - g.coeff k := fun k =>
    Polynomial.coeff_sub f g k
  have hh_cn : h.coeff n = cn := by
    rw [hh_coeff n, hg_coeff n]
    simp only [↓reduceIte]
    have hfn : f.coeff n = f.leadingCoeff := rfl
    rw [hfn, ← hsum]; ring
  have hh_c0 : h.coeff 0 = c0 := by
    rw [hh_coeff 0, hg_c0]
  have hh_natDeg : h.natDegree = n := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hh_coeff k, Polynomial.coeff_eq_zero_of_natDegree_lt hk, hg_coeff k]
      have h1 : k ≠ n := by omega
      have h2 : ¬ (1 ≤ k ∧ k < n) := by omega
      have h3 : k ≠ 0 := by omega
      simp [h1, h2, h3]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hh_cn]; exact hcn_ne
  have hh_ne : h ≠ 0 := by
    intro h0
    have := hh_cn
    rw [h0, Polynomial.coeff_zero] at this
    exact hcn_ne this.symm
  have hh_deg : h.degree = f.degree := by
    rw [Polynomial.degree_eq_natDegree hh_ne, Polynomial.degree_eq_natDegree hf_ne, hh_natDeg]
  have hh_lead : h.leadingCoeff = cn := by
    rw [Polynomial.leadingCoeff, hh_natDeg, hh_cn]
  have hg_prim : g.IsPrimitive := by
    apply isPrimitive_of_coprime_coeffs (i := n) (j := 0)
    rw [hg_coeff n, hg_c0]; simpa using hcop_b
  have hh_prim : h.IsPrimitive := by
    apply isPrimitive_of_coprime_coeffs (i := n) (j := 0)
    rw [hh_cn, hh_c0]; exact hcop_c
  have hg_irred : Irreducible g := by
    apply Polynomial.irreducible_of_eisenstein_criterion hP.isPrime
    · rw [hg_lead]; exact hbnP
    · intro k hk
      rw [hg_deg, Polynomial.degree_eq_natDegree hf_ne, Nat.cast_lt] at hk
      rw [hg_coeff k]
      have hkn : k ≠ n := by omega
      by_cases hk0 : k = 0
      · subst hk0; simp [hkn, hb0_mem]
      · have hkmid : 1 ≤ k ∧ k < n := ⟨by omega, hk⟩
        simp [hkn, hkmid]
        exact Ideal.mul_mem_left P (f.coeff k) hpP
    · rw [hg_deg]; exact lt_of_lt_of_le (by decide) hf
    · rw [hg_c0]; exact hb0_nsq
    · exact hg_prim
  have hh_irred : Irreducible h := by
    apply Polynomial.irreducible_of_eisenstein_criterion hQ.isPrime
    · rw [hh_lead]; exact hcnQ
    · intro k hk
      rw [hh_deg, Polynomial.degree_eq_natDegree hf_ne, Nat.cast_lt] at hk
      by_cases hk0 : k = 0
      · subst hk0; rw [hh_c0]; exact hc0_mem
      · have hkmid : 1 ≤ k ∧ k < n := ⟨by omega, hk⟩
        have hkn : k ≠ n := by omega
        rw [hh_coeff k, hg_coeff k]
        simp [hkn, hkmid]
        have : f.coeff k - f.coeff k * p = f.coeff k * q := by
          calc f.coeff k - f.coeff k * p = f.coeff k * (1 - p) := by ring
            _ = f.coeff k * q := by rw [show 1 - p = q by linear_combination -hpq]
        rw [this]
        exact Ideal.mul_mem_left Q (f.coeff k) hqQ
    · rw [hh_deg]; exact lt_of_lt_of_le (by decide) hf
    · rw [hh_c0]; exact hc0_nsq
    · exact hh_prim
  exact ⟨g, h, hg_irred, hh_irred, hg_deg, hh_deg, by dsimp [h]; ring⟩

end PollackHelper

theorem Conjectures.Goldbach.PolyNoetherianTwoIrreducibles : (by
    classical
    exact ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R],
      (∃ m : ℕ → Ideal R, (∀ k, (m k).IsMaximal) ∧ Function.Injective m) →
      ∀ f : Polynomial R, 1 ≤ f.degree →
        ∃ g h : Polynomial R, Irreducible g ∧ Irreducible h ∧
          g.degree = f.degree ∧ h.degree = f.degree ∧ f = g + h) := by
  intro R _ _ _ ⟨m, hm, hinj⟩ f hf
  set a := f.leadingCoeff
  by_cases hcase1 : ∃ P Q : Ideal R, P.IsMaximal ∧ Q.IsMaximal ∧ P ≠ Q ∧ a - 1 ∉ P ∧ a - 1 ∉ Q
  · rcases hcase1 with ⟨P, Q, hP, hQ, hPQ, haP, haQ⟩
    refine PollackHelper.exists_split_of_coprime_lead f hf P Q hP hQ hPQ 1 (a - 1) (by ring) ?_ ?_ haP haQ ?_
    · exact fun h1 => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    · exact fun h1 => hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
    · rw [eq_top_iff]
      intro x _
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (one_dvd x))
  · push Not at hcase1
    have hinf := PollackHelper.exists_infinitely_many_ge_three_residue m hm hinj
    -- Drop at most one index where a - 1 ∉ m k
    have hinf_in : Set.Infinite {k : ℕ | (∃ x : R, x ∉ m k ∧ x - 1 ∉ m k) ∧ a - 1 ∈ m k} := by
      have hsub_fin : {k : ℕ | a - 1 ∉ m k}.Finite := by
        by_contra hnotfin
        have hinf' : Set.Infinite {k : ℕ | a - 1 ∉ m k} := hnotfin
        obtain ⟨k1, hk1⟩ := hinf'.nonempty
        obtain ⟨k2, hk2, hne⟩ := (hinf'.sdiff (Set.finite_singleton k1)).nonempty
        have hk12 : k2 ≠ k1 := by simpa using hne
        exact hk2 (hcase1 (m k1) (m k2) (hm k1) (hm k2) (fun h => hk12 (hinj h).symm) hk1)
      have hdiff : Set.Infinite ({k : ℕ | ∃ x : R, x ∉ m k ∧ x - 1 ∉ m k} \ {k : ℕ | a - 1 ∉ m k}) :=
        hinf.sdiff hsub_fin
      exact hdiff.mono (by rintro k ⟨hk1, hk2⟩; exact ⟨hk1, by simpa using hk2⟩)
    obtain ⟨k1, ⟨⟨xP, hxP0, hxP1⟩, ha1P⟩⟩ := hinf_in.nonempty
    obtain ⟨k2, ⟨⟨xQ, hxQ0, hxQ1⟩, ha1Q⟩, hne12⟩ := (hinf_in.sdiff (Set.finite_singleton k1)).nonempty
    have hk12 : k2 ≠ k1 := by simpa using hne12
    set P := m k1
    set Q := m k2
    have hP : P.IsMaximal := hm k1
    have hQ : Q.IsMaximal := hm k2
    have hPQ : P ≠ Q := fun h => hk12 (hinj h).symm
    have hP_sup_Q : P ⊔ Q = ⊤ := PollackHelper.maximal_sup_eq_top hP hQ hPQ
    by_cases ha_unit : ∀ M : Ideal R, M.IsMaximal → a ∉ M
    · obtain ⟨bn, hbnP, hbnQ⟩ := PollackHelper.crt_two hP_sup_Q xP xQ
      set cn := a - bn
      have hbn_nP : bn ∉ P := fun h => hxP0 (by
        have : xP = bn - (bn - xP) := by ring
        rw [this]; exact P.sub_mem h hbnP)
      have hbn_nQ : bn ∉ Q := fun h => hxQ0 (by
        have : xQ = bn - (bn - xQ) := by ring
        rw [this]; exact Q.sub_mem h hbnQ)
      have hcn_nP : cn ∉ P := fun h => hxP1 (by
        have : xP - 1 = (a - 1) - cn - (bn - xP) := by dsimp [cn]; ring
        rw [this]; exact P.sub_mem (P.sub_mem ha1P h) hbnP)
      have hcn_nQ : cn ∉ Q := fun h => hxQ1 (by
        have : xQ - 1 = (a - 1) - cn - (bn - xQ) := by dsimp [cn]; ring
        rw [this]; exact Q.sub_mem (Q.sub_mem ha1Q h) hbnQ)
      have hcop : Ideal.span {bn} ⊔ Ideal.span {cn} = ⊤ := by
        by_contra hne
        obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
        have hbnM : bn ∈ M := hle (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton bn)))
        have hcnM : cn ∈ M := hle (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton cn)))
        have haM : a ∈ M := by
          have : a = bn + cn := by dsimp [cn]; ring
          rw [this]; exact M.add_mem hbnM hcnM
        exact ha_unit M hM haM
      exact PollackHelper.exists_split_of_coprime_lead f hf P Q hP hQ hPQ bn cn (by dsimp [cn]; ring)
        hbn_nP hbn_nQ hcn_nP hcn_nQ hcop
    · push Not at ha_unit
      obtain ⟨M0, hM0, haM0⟩ := ha_unit
      have ha1_nM0 : a - 1 ∉ M0 := by
        intro hmem
        have h1 : (1 : R) ∈ M0 := by
          have : (1 : R) = a - (a - 1) := by ring
          rw [this]; exact M0.sub_mem haM0 hmem
        exact hM0.ne_top (Ideal.eq_top_of_isUnit_mem M0 h1 isUnit_one)
      have hPM0 : P ≠ M0 := fun h => ha1_nM0 (h ▸ ha1P)
      have hQM0 : Q ≠ M0 := fun h => ha1_nM0 (h ▸ ha1Q)
      have hP_sup_M0 : P ⊔ M0 = ⊤ := PollackHelper.maximal_sup_eq_top hP hM0 hPM0
      have hQ_sup_M0 : Q ⊔ M0 = ⊤ := PollackHelper.maximal_sup_eq_top hQ hM0 hQM0
      obtain ⟨bn, hbnP, hbnQ, hbnM0⟩ := PollackHelper.crt_three hP_sup_Q hP_sup_M0 hQ_sup_M0 xP xQ 1
      set cn := a - bn
      have hbn_nP : bn ∉ P := fun h => hxP0 (by
        have : xP = bn - (bn - xP) := by ring
        rw [this]; exact P.sub_mem h hbnP)
      have hbn_nQ : bn ∉ Q := fun h => hxQ0 (by
        have : xQ = bn - (bn - xQ) := by ring
        rw [this]; exact Q.sub_mem h hbnQ)
      have hcn_nP : cn ∉ P := fun h => hxP1 (by
        have : xP - 1 = (a - 1) - cn - (bn - xP) := by dsimp [cn]; ring
        rw [this]; exact P.sub_mem (P.sub_mem ha1P h) hbnP)
      have hcn_nQ : cn ∉ Q := fun h => hxQ1 (by
        have : xQ - 1 = (a - 1) - cn - (bn - xQ) := by dsimp [cn]; ring
        rw [this]; exact Q.sub_mem (Q.sub_mem ha1Q h) hbnQ)
      have hcop : Ideal.span {bn} ⊔ Ideal.span {cn} = ⊤ := by
        by_contra hne
        obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
        have hbnM : bn ∈ M := hle (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton bn)))
        have hcnM : cn ∈ M := hle (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton cn)))
        have haM : a ∈ M := by
          have : a = bn + cn := by dsimp [cn]; ring
          rw [this]; exact M.add_mem hbnM hcnM
        have hMeq : M = M0 := by
          by_contra hMne
          have ha1M : a - 1 ∈ M := hcase1 M0 M hM0 hM (Ne.symm hMne) ha1_nM0
          have h1M : (1 : R) ∈ M := by
            have : (1 : R) = a - (a - 1) := by ring
            rw [this]; exact M.sub_mem haM ha1M
          exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
        subst hMeq
        have h1M : (1 : R) ∈ M := by
          have : (1 : R) = bn - (bn - 1) := by ring
          rw [this]; exact M.sub_mem hbnM hbnM0
        exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
      exact PollackHelper.exists_split_of_coprime_lead f hf P Q hP hQ hPQ bn cn (by dsimp [cn]; ring)
        hbn_nP hbn_nQ hcn_nP hcn_nQ hcop

