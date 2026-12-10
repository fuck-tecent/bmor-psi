import Mathlib

open Finset
open scoped BigOperators
namespace ShortIntervalExceptions.RankPacking

abbrev Lattice (s : ℕ) := Fin s → ℤ

/-- No relation between independent parity columns can acquire a new kernel
when the modulus is doubled in a torsion-free lattice. -/
theorem lift_parity {s r : ℕ} (u : Fin r → Lattice s)
    (ind : LinearIndependent (ZMod 2) (fun i k => (u i k : ZMod 2))) (n : ℕ)
    (c : Fin r → ℤ) (h : ∀ k, (2:ℤ)^n ∣ ∑ i, c i * u i k) :
    ∀ i, (2:ℤ)^n ∣ c i := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have htwo (k) : (2:ℤ) ∣ ∑ i, c i * u i k :=
      dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) (h k)
    have hz : ∑ i, (c i : ZMod 2) • (fun k => (u i k : ZMod 2)) = 0 := by
      ext k
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (htwo k)
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh
    have hc (i) : (2:ℤ) ∣ c i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (Fintype.linearIndependent_iff.mp ind _ hz i)
    choose b hb using hc
    have hb' (k) : (2:ℤ)^n ∣ ∑ i, b i * u i k := by
      obtain ⟨t,ht⟩ := h k
      use t
      have eq : ∑ i, c i * u i k = 2 * ∑ i, b i * u i k := by
        rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; rw [hb]; ring
      rw [eq,pow_succ] at ht
      linarith
    intro i
    obtain ⟨t,ht⟩ := ih b hb' i
    exact ⟨t, by rw [hb i,ht,pow_succ]; ring⟩

/-- Encode one thin-set lattice point and all r base-g digits, g a power of two. -/
def pack {s r : ℕ} (u : Fin r → Lattice s) (n : ℕ)
    (p : Lattice s × (Fin r → Fin (2^n))) : Lattice s :=
  fun k => (2:ℤ)^n * p.1 k + ∑ i, (p.2 i : ℤ) * u i k

theorem pack_injective {s r : ℕ} (u : Fin r → Lattice s)
    (ind : LinearIndependent (ZMod 2) (fun i k => (u i k : ZMod 2))) (n : ℕ) :
    Function.Injective (pack u n) := by
  rintro ⟨b,e⟩ ⟨b',e'⟩ eq
  have rel (k) : (2:ℤ)^n ∣ ∑ i, ((e i:ℤ)-(e' i:ℤ)) * u i k := by
    refine ⟨b' k-b k,?_⟩
    have hk := congrFun eq k
    simp only [pack] at hk
    simp_rw [sub_mul, sum_sub_distrib]
    linarith
  have dg : e=e' := by
    funext i
    have he := lift_parity u ind n _ rel i
    have hm : (2:ℤ)^n = ((2^n:ℕ):ℤ) := by push_cast; rfl
    rw [hm] at he
    have h1 := (e i).isLt
    have h2 := (e' i).isLt
    apply Fin.ext
    have hmod : (e' i : ℤ) ≡ (e i : ℤ) [ZMOD ((2^n:ℕ):ℤ)] := Int.modEq_iff_dvd.mpr he
    change _ % _ = _ % _ at hmod
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h2),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h1)] at hmod
    exact_mod_cast hmod.symm
  subst e'
  have hb : b=b' := by
    funext k
    have hk := congrFun eq k
    simp only [pack,add_left_inj] at hk
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^n ≠ 0) hk
  rw [hb]

/-- Enough independent directions force g^r times the thin-set size inside
any thick set that contains their encodings with injective projection. -/
theorem packing_lower {s r : ℕ} (u : Fin r → Lattice s)
    (ind : LinearIndependent (ZMod 2) (fun i k => (u i k : ZMod 2))) (n : ℕ)
    (B : Finset (Lattice s)) (F : Finset ℤ) (π : Lattice s → ℤ)
    (hmem : ∀ b ∈ B, ∀ e, π (pack u n (b,e)) ∈ F)
    (hbox : Set.InjOn π ((pack u n) '' (↑(B ×ˢ (univ : Finset (Fin r → Fin (2^n)))) : Set _))) :
    B.card * (2^n)^r ≤ F.card := by
  classical
  have hh := Finset.card_le_card_of_injOn (s := B ×ˢ (univ : Finset (Fin r → Fin (2^n))))
    (t := F) (fun p => π (pack u n p))
    (fun p hp => hmem p.1 (mem_product.mp hp).1 p.2)
    (fun p hp q hq he => pack_injective u ind n (hbox ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ he))
  simpa using hh

/-- The parity images of an integral generating set span the parity lattice. -/
theorem parity_span {s : ℕ} (B : Finset (Lattice s))
    (h : Submodule.span ℤ (↑B : Set (Lattice s)) = ⊤) :
    Submodule.span (ZMod 2) (Set.range (fun b : B => fun k => ((b.val k : ℤ) : ZMod 2))) = ⊤ := by
  classical
  let V := Submodule.span (ZMod 2) (Set.range (fun b : B => fun k => ((b.val k : ℤ) : ZMod 2)))
  have hh (x : Lattice s) : (fun k => (x k : ZMod 2)) ∈ V := by
    have hx : x ∈ Submodule.span ℤ (↑B : Set (Lattice s)) := by rw [h]; trivial
    refine Submodule.span_induction (p := fun x _ => (fun k => (x k : ZMod 2)) ∈ V) ?_ ?_ ?_ ?_ hx
    · intro x hx; exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
    · convert V.zero_mem using 1; ext k; simp
    · intro x y _ _ hx hy
      convert V.add_mem hx hy using 1; ext k; simp
    · intro a x _ hx
      convert V.smul_mem (a : ZMod 2) hx using 1; ext k; simp
  apply top_unique
  intro v _
  simpa using hh (fun k => ((v k).val : ℤ))

theorem independent_thin_columns {s r : ℕ} (hrs : r ≤ s) (B : Finset (Lattice s))
    (h : Submodule.span ℤ (↑B : Set (Lattice s)) = ⊤) :
    ∃ u : Fin r → Lattice s, (∀ i, u i ∈ B) ∧
      LinearIndependent (ZMod 2) (fun i k => (u i k : ZMod 2)) := by
  classical
  let v := fun b : B => fun k => ((b.val k : ℤ) : ZMod 2)
  obtain ⟨I,a,hin,hsp,hli⟩ := exists_linearIndependent' (ZMod 2) v
  let : Finite I := Finite.of_injective a hin
  let := Fintype.ofFinite I
  have htop : Submodule.span (ZMod 2) (Set.range (v ∘ a)) = ⊤ := hsp.trans (parity_span B h)
  have hcard : Fintype.card I = s := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.mk hli htop.ge)]
    simp
  let e := (Fin.castLEEmb hrs).trans (Fintype.equivFinOfCardEq hcard).symm.toEmbedding
  exact ⟨fun i => (a (e i)).val, fun i => (a (e i)).property, hli.comp e e.injective⟩

/-- The new counting step of Appendix B. The wide set F need only contain
projections of points with small phases. There is no injectivity assumption
on all of the lattice. -/
theorem rank_of_phase_growth {s r n : ℕ} {Γ : Type*} (B : Finset (Lattice s))
    (F : Finset ℤ) (π : Lattice s → ℤ) (phase : Γ → Lattice s →+ ℝ)
    {ε R : ℝ} (_hε : 0 ≤ ε)
    (hgen : Submodule.span ℤ (↑B : Set (Lattice s)) = ⊤)
    (hthin : ∀ b ∈ B, ∀ ξ, |phase ξ b| ≤ ε)
    (hwidth : ((2:ℝ)^n + r*(2:ℝ)^n)*ε ≤ R)
    (hF : ∀ x, (∀ ξ, |phase ξ x| ≤ R) → π x ∈ F)
    (hinj : Set.InjOn π {x | ∀ ξ, |phase ξ x| ≤ R})
    (hgrowth : F.card < B.card * (2^n)^r) : s < r := by
  classical
  by_contra! h
  obtain ⟨u,hu,hli⟩ := independent_thin_columns h B hgen
  have hph (b) (hb : b ∈ B) (e : Fin r → Fin (2^n)) (ξ) :
      |phase ξ (pack u n (b,e))| ≤ R := by
    let w := phase ξ
    have heq : pack u n (b,e) = ((2:ℤ)^n) • b + ∑ i, (e i : ℤ) • u i := by
      ext k
      simp [pack, Finset.sum_apply, zsmul_eq_mul]
    rw [heq, map_add, map_sum, map_zsmul]
    simp_rw [map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    have hterm (i : Fin r) : |((e i : ℕ):ℝ) * w (u i)| ≤ (2:ℝ)^n * ε := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((e i : ℕ):ℝ))]
      exact mul_le_mul (by exact_mod_cast (e i).isLt.le) (hthin _ (hu i) ξ) (abs_nonneg _) (by positivity)
    have hsum := (Finset.abs_sum_le_sum_abs (fun i : Fin r => ((e i : ℕ):ℝ)*w (u i)) univ).trans
      (Finset.sum_le_sum (fun i _ => hterm i))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have hb' : |(2:ℝ)^n*w b| ≤ (2:ℝ)^n*ε := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n)]
      exact mul_le_mul_of_nonneg_left (hthin b hb ξ) (by positivity)
    exact (abs_add_le _ _).trans <| (add_le_add hb' hsum).trans (by nlinarith)
  have hh := packing_lower u hli n B F π (fun b hb e => hF _ (hph b hb e))
    (hinj.mono (by rintro _ ⟨⟨b,e⟩,hp,rfl⟩; exact hph b (mem_product.mp hp).1 e))
  omega

/-- A quarter-power digit alphabet pays for the full Bohr growth cost
exp(81 d log d) in at most ceil(400d) independent directions. -/
theorem enough_digits {d : ℝ} (hd : 2 ≤ d) {n : ℕ}
    (hg : d^(1/4:ℝ) ≤ (2:ℝ)^n) :
    16 * Real.exp (81*d*Real.log d) < (((2^n)^⌈400*d⌉₊ : ℕ):ℝ) := by
  have hd0 : 0 < d := by linarith
  have hld : 0 < Real.log d := Real.log_pos (by linarith)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hd0 _) hg
  rw [Real.log_rpow hd0] at hlog
  have hr := Nat.le_ceil (400*d)
  have hlog16 : Real.log 16 ≤ 4*Real.log d := calc
    Real.log 16 = Real.log ((2:ℝ)^4) := by norm_num
    _ = 4*Real.log 2 := by rw [Real.log_pow]; norm_num
    _ ≤ 4*Real.log d := by gcongr
  push_cast
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,Real.log_pow]
  have h1 := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (⌈400*d⌉₊:ℝ))
  have h2 := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 1/4*Real.log d)
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) hld.le]

/-- Rank expressed in the doubling parameter. The geometric hypotheses are
the thin and wide Bohr estimates immediately preceding (80) in the paper. -/
theorem linear_rank {s n : ℕ} {Γ : Type*} (B : Finset (Lattice s)) (F : Finset ℤ)
    (π : Lattice s → ℤ) (phase : Γ → Lattice s →+ ℝ)
    {d K D ε R : ℝ} (hd : 2 ≤ d) (hD : d ≤ D * Real.log (2*K))
    (hg : d^(1/4:ℝ) ≤ (2:ℝ)^n) (hb : B.Nonempty)
    (hε : 0 ≤ ε) (hgen : Submodule.span ℤ (↑B : Set (Lattice s)) = ⊤)
    (hthin : ∀ b ∈ B, ∀ ξ, |phase ξ b| ≤ ε)
    (hwidth : ((2:ℝ)^n + (⌈400*d⌉₊:ℝ)*(2:ℝ)^n)*ε ≤ R)
    (hF : ∀ x, (∀ ξ, |phase ξ x| ≤ R) → π x ∈ F)
    (hinj : Set.InjOn π {x | ∀ ξ, |phase ξ x| ≤ R})
    (hvol : (F.card:ℝ) ≤ (B.card:ℝ)*(16*Real.exp (81*d*Real.log d))) :
    (s:ℝ) ≤ (400*D)*Real.log (2*K) := by
  have hb' : (0:ℝ) < B.card := by exact_mod_cast hb.card_pos
  have hh := hvol.trans_lt (mul_lt_mul_of_pos_left (enough_digits hd hg) hb')
  have hn : F.card < B.card * (2^n)^⌈400*d⌉₊ := by exact_mod_cast hh
  have hs := rank_of_phase_growth B F π phase hε hgen hthin hwidth hF hinj hn
  have hsl : (s:ℝ) < (⌈400*d⌉₊:ℝ) := by exact_mod_cast hs
  have hs1 : (s:ℝ)+1 ≤ (⌈400*d⌉₊:ℝ) := by exact_mod_cast hs
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 400*d by positivity)
  nlinarith

end ShortIntervalExceptions.RankPacking
