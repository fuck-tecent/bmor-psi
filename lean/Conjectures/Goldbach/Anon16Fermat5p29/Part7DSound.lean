import Conjectures.Goldbach.Anon16Fermat5p29.Part7DNorm

noncomputable section
namespace Fermat529.D29
open NumberField
theorem scale_term (i j : ℕ) (h : 16*29 ≤ j*29 + 17*i) :
    (5:𝓞 K)^16 ∣ 5^j*lambda^i := by
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd,
    ← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 29 ≠ 0),
    Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm i,pow_mul lambda,lambda_pow,mul_pow,
    ←pow_mul,mul_left_comm,←pow_add]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _

end Fermat529.D29

namespace Fermat529.DCert
open Fermat511.NormCert NumberField Fermat529.D29 Fermat529.Certificate Ideal
open scoped nonZeroDivisors

theorem expand_dvd (b n x : ℕ) (hn : n ≤ 29) :
    (5:𝓞 K)^16 ∣ lambda^(29-n) * valAt lambda (expand b n x) := by
  induction n generalizing x with
  | zero => simp [expand,valAt]
  | succ n ih =>
    rw [expand,valAt,mul_add]
    apply dvd_add
    · rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_left_comm,
        mul_comm (lambda ^ _)]
      exact dvd_mul_of_dvd_right (scale_term _ _ (by omega)) _
    · rw [←mul_assoc,←pow_succ,show 29-(n+1)+1=29-n by omega]
      exact ih _ (by omega)

theorem vector_dvd (t : ℕ) : (5:𝓞 K)^16 ∣ valAt lambda (vector t) := by
  simpa only [vector,Nat.sub_self,pow_zero,one_mul] using
    expand_dvd (2^(t % 32)) 29 (t/32) le_rfl

variable {P : (Ideal (𝓞 K))⁰} {q p : ℕ}

theorem of_vector (hP : (P:Ideal (𝓞 K)).IsPrime) (h5 : (5:𝓞 K) ∉ (P:Ideal (𝓞 K)))
    (hq : absNorm (P:Ideal (𝓞 K)) = q) {t : ℕ} (hv : valid q t = true)
    (hm : valAt lambda (vector t) ∈ (P:Ideal (𝓞 K))) : Relation P := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨a,ha⟩ := vector_dvd t
  have hmem : a ∈ (P:Ideal (𝓞 K)) := by
    rw [ha] at hm
    exact (hP.mem_or_mem hm).resolve_left (fun h => h5 (hP.mem_of_pow_mem 16 h))
  have he := size_eq (vector t) hv.1.1
  rw [ha,map_mul,Int.natAbs_mul,←absNorm_span_singleton,
    show (5:𝓞 K)^16 = ((5^16:ℕ):𝓞 K) by rw [Nat.cast_pow,Nat.cast_ofNat],
    absNorm_span_natCast,RingOfIntegers.rank,field_degree] at he
  have hne : a ≠ 0 := by
    intro h
    rw [h,Algebra.norm_zero,Int.natAbs_zero,mul_zero] at he
    exact (ne_of_gt hv.1.2) he
  refine Or.inr ⟨1,a,hne,by simpa only [OneMemClass.coe_one,one_pow,mul_one] using hmem,?_⟩
  simp only [OneMemClass.coe_one,map_one,one_pow,mul_one,hq]
  exact lt_of_mul_lt_mul_left' (a:=(5^16)^29) (he ▸ hv.2)

variable {F : Type*} [Field F]

def Hit (x : F) (q : ℕ) : Prop :=
  ∃ t, valid q t = true ∧ valAt x (vector t) = 0

theorem atZ_eq (x : ℤ) (u : List ℤ) : atZ x u = atInt u x := by
  induction u with
  | nil => rfl
  | cons c u ih => simp [atZ,atInt,ih]

variable [CharP F p] [Fintype F]

theorem line_hit {r t : ℕ} (h : line p r t = true) :
    (r : F)^29 = 2 * 5^17 ∧ Hit (r:F) p := by
  simp only [line,Bool.and_eq_true,beq_iff_eq] at h
  have he : (↑(r^29:ℕ) : F) = ↑(2 * 5^17:ℕ) :=
    (CharP.natCast_eq_natCast F p).mpr h.1.1
  refine ⟨by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he, t,h.2,?_⟩
  have hh := h.1.2
  rw [atZ_eq] at hh
  exact vanishing_at (p:=p) (Int.cast_natCast r).symm hh

theorem lines_hit {l : ℕ} {vs : List ℕ} (hp : p.Prime) (h : lines p l vs = true) :
    ∃ s : Finset F, s.card = vs.length ∧ ∀ x ∈ s,
      (∃ r : ℕ, l < r ∧ r < p ∧ x = r) ∧ x^29 = 2 * 5^17 ∧ Hit x p := by
  classical
  induction vs generalizing l with
  | nil => exact ⟨∅,rfl,by simp⟩
  | cons v vs ih =>
    rw [lines,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨s,hs,hh⟩ := ih h.2
    have hr := Nat.mod_lt v hp.pos
    have hn : (↑(v % p):F) ∉ s := by
      intro hmem
      obtain ⟨r,hl,hr',he⟩ := (hh _ hmem).1
      have he' := (CharP.natCast_eq_natCast F p).mp he
      change (v % p) % p = r % p at he'
      rw [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hr'] at he'
      exact hl.ne he'
    refine ⟨insert (↑(v % p):F) s, by rw [Finset.card_insert_of_notMem hn,hs,List.length_cons],?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨⟨_,h.1.1,hr,rfl⟩,line_hit h.1.2⟩
    obtain ⟨⟨r,hl,hr',he⟩,ht⟩ := hh _ hx
    exact ⟨⟨r,h.1.1.trans hl,hr',he⟩,ht⟩

open Polynomial

theorem all_lines {vs : List ℕ} (hp : p.Prime) (h : lines p 0 vs = true)
    (hl : vs.length = 29) {x : F} (hx : x^29 = 2 * 5^17) : Hit x p := by
  classical
  obtain ⟨s,hs,hh⟩ := lines_hit (F:=F) hp h
  let g : F[X] := X^29 - C (2*5^17)
  have hmem (z : F) (hz : z^29 = 2*5^17) : z ∈ g.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 29) _)]
    simp [IsRoot.def,hz]
  have he : s = g.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => hmem z (hh z hz).2.1) ?_
    rw [hs,hl]
    exact g.roots.toFinset_card_le.trans ((card_roots' g).trans_eq (natDegree_X_pow_sub_C _))
  exact (hh x (he.symm ▸ hmem x hx)).2.2

theorem impossible_test (hp : p.Prime) (ha : possible 17 p p)
    (hd : (p-1) % 29 = 0) : (2*5^17)^((p-1)/29) % p = 1 := by
  have he := ha ((p-1)/29) (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm
  have hmod : radicand 17 ^ ((p-1)/29) ≡ (1:ℤ) [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd,←neg_sub,dvd_neg]
    exact Int.dvd_of_emod_eq_zero he
  change _ % _ = _ % _ at hmod
  rw [Int.emod_eq_of_lt (by decide : (0:ℤ) ≤ 1) (by exact_mod_cast hp.one_lt)] at hmod
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mod]
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  simpa only [radicand] using hmod

theorem check_hit {vs : List ℕ} (hp : p.Prime) (h5 : p ≠ 5) (h29 : p ≠ 29)
    (ha : possible 17 p p) (hc : check p vs = true)
    (hf : Fintype.card F = p) {x : F} (hx : x^29 = 2 * 5^17) : Hit x p := by
  cases vs with
  | nil =>
    simp only [check,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne] at hc
    rcases hc with (h|h)|⟨hd,hn⟩
    · exact (h5 h).elim
    · exact (h29 h).elim
    · exact (hn (impossible_test hp ha hd)).elim
  | cons v vs =>
    cases vs with
    | nil =>
      simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
        bne_iff_ne] at hc
      rcases hc with ⟨⟨hl,hu⟩,hd⟩ | ⟨hd,he⟩
      · exact ((hp.eq_one_or_self_of_dvd v (Nat.dvd_of_mod_eq_zero hd)).elim hl.ne' hu.ne).elim
      have hco : (Fintype.card F - 1).Coprime 29 := by
        rw [hf,Nat.coprime_comm,(show Nat.Prime 29 by decide).coprime_iff_not_dvd]
        exact fun h => hd (Nat.mod_eq_zero_of_dvd h)
      obtain ⟨hr,ht⟩ := line_hit (F:=F) he
      exact (inj29 hco (hx.trans hr.symm) : x = _) ▸ ht
    | cons v' vs =>
      rw [check,Bool.and_eq_true,beq_iff_eq] at hc <;> try simp
      exact all_lines hp hc.2 hc.1 hx

end Fermat529.DCert
end
