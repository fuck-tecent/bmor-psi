import Conjectures.Goldbach.Anon16Fermat5p23.Part12Pack
import Conjectures.Goldbach.Anon16Fermat5p23.Part2Descent

/- Adapted from Anon16Fermat5p29.Part7DSound. When there is more than
   one root, a strictly increasing list of 23 roots suffices to cover
   every root in the residue field. -/
noncomputable section
namespace Fermat523.Pack
open Fermat511.NormCert Fermat523.D23.Certificate
variable {v p : ℕ}
variable {F : Type*} [Field F]

def Hit (v : ℕ) (x : F) (q : ℕ) : Prop :=
  ∃ t, valid v q t = true ∧ valAt x (vector v t) = 0

theorem atZ_eq (x : ℤ) (u : List ℤ) : atZ x u = atInt u x := by
  induction u with
  | nil => rfl
  | cons c u ih => simp [atZ,atInt,ih]

variable [CharP F p] [Fintype F]

theorem line_hit {r t : ℕ} (h : line v p r t = true) :
    (r : F)^23 = 2 * 5^v ∧ Hit v (r:F) p := by
  simp only [line,Bool.and_eq_true,beq_iff_eq] at h
  have he : (↑(r^23:ℕ) : F) = ↑(2 * 5^v:ℕ) :=
    (CharP.natCast_eq_natCast F p).mpr h.1.1
  refine ⟨by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he, t,h.2,?_⟩
  have hh := h.1.2
  rw [atZ_eq] at hh
  exact vanishing_at (p:=p) (Int.cast_natCast r).symm hh

theorem lines_hit {l : ℕ} {vs : List ℕ} (hp : p.Prime) (h : lines v p l vs = true) :
    ∃ s : Finset F, s.card = vs.length ∧ ∀ x ∈ s,
      (∃ r : ℕ, l < r ∧ r < p ∧ x = r) ∧ x^23 = 2 * 5^v ∧ Hit v x p := by
  classical
  induction vs generalizing l with
  | nil => exact ⟨∅,rfl,by simp⟩
  | cons a vs ih =>
    rw [lines,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨s,hs,hh⟩ := ih h.2
    have hr := Nat.mod_lt a hp.pos
    have hn : (↑(a % p):F) ∉ s := by
      intro hmem
      obtain ⟨r,hl,hr',he⟩ := (hh _ hmem).1
      have he' := (CharP.natCast_eq_natCast F p).mp he
      change (a % p) % p = r % p at he'
      rw [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hr'] at he'
      exact hl.ne he'
    refine ⟨insert (↑(a % p):F) s, by rw [Finset.card_insert_of_notMem hn,hs,List.length_cons],?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨⟨_,h.1.1,hr,rfl⟩,line_hit h.1.2⟩
    obtain ⟨⟨r,hl,hr',he⟩,ht⟩ := hh _ hx
    exact ⟨⟨r,h.1.1.trans hl,hr',he⟩,ht⟩

open Polynomial

theorem all_lines {vs : List ℕ} (hp : p.Prime) (h : lines v p 0 vs = true)
    (hl : vs.length = 23) {x : F} (hx : x^23 = 2 * 5^v) : Hit v x p := by
  classical
  obtain ⟨s,hs,hh⟩ := lines_hit (F:=F) hp h
  let g : F[X] := X^23 - C (2*5^v)
  have hmem (z : F) (hz : z^23 = 2*5^v) : z ∈ g.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 23) _)]
    simp [IsRoot.def,hz]
  have he : s = g.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => hmem z (hh z hz).2.1) ?_
    rw [hs,hl]
    exact g.roots.toFinset_card_le.trans ((card_roots' g).trans_eq (natDegree_X_pow_sub_C _))
  exact (hh x (he.symm ▸ hmem x hx)).2.2

theorem impossible_test (hp : p.Prime) (ha : possible v p p)
    (hd : (p-1) % 23 = 0) : (2*5^v)^((p-1)/23) % p = 1 := by
  have he := ha ((p-1)/23) (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm
  have hmod : radicand v ^ ((p-1)/23) ≡ (1:ℤ) [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd,←neg_sub,dvd_neg]
    exact Int.dvd_of_emod_eq_zero he
  change _ % _ = _ % _ at hmod
  rw [Int.emod_eq_of_lt (by decide : (0:ℤ) ≤ 1) (by exact_mod_cast hp.one_lt)] at hmod
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mod]
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  simpa only [radicand] using hmod

theorem check_hit {vs : List ℕ} (hp : p.Prime) (h5 : p ≠ 5) (h23 : p ≠ 23)
    (ha : possible v p p) (hc : check v p vs = true)
    (hf : Fintype.card F = p) {x : F} (hx : x^23 = 2 * 5^v) : Hit v x p := by
  cases vs with
  | nil =>
    simp only [check,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne] at hc
    rcases hc with (h|h)|⟨hd,hn⟩
    · exact (h5 h).elim
    · exact (h23 h).elim
    · exact (hn (impossible_test hp ha hd)).elim
  | cons a vs =>
    cases vs with
    | nil =>
      simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
        bne_iff_ne] at hc
      rcases hc with ⟨⟨hl,hu⟩,hd⟩ | ⟨hd,he⟩
      · exact ((hp.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero hd)).elim hl.ne' hu.ne).elim
      have hco : (Fintype.card F - 1).Coprime 23 := by
        rw [hf,Nat.coprime_comm,(show Nat.Prime 23 by decide).coprime_iff_not_dvd]
        exact fun h => hd (Nat.mod_eq_zero_of_dvd h)
      obtain ⟨hr,ht⟩ := line_hit (F:=F) he
      exact (inj23 hco (hx.trans hr.symm) : x = _) ▸ ht
    | cons a' vs =>
      rw [check,Bool.and_eq_true,beq_iff_eq] at hc <;> try simp
      exact all_lines hp hc.2 hc.1 hx

end Fermat523.Pack
end
