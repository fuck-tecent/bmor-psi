import Conjectures.Goldbach.FctQuartic.Score

/- The square roots of the two linear factors of Y - X furnish
   two opposite ratios. The two signs share the same content. -/
noncomputable section
namespace Quartic
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix

variable {p : Nat.Primes} {a b x y : PadicAlgCl p.val} {m r u : ℝ} {n A J C : ℕ}

def Pair (p : Nat.Primes) (a b : PadicAlgCl p.val) (G : ℝ) : Prop :=
  ∃ f g, square.Local p (21/8) (a/b) f ∧ square.Local p (21/8) (-(a/b)) g ∧
    square.padMin a b ≤ w p / 2 ∧ 2*G ≤ f+g+2*square.padMin a b

lemma zero_pair {α β D : ℝ} (ha : VExact p.val (a^2) α) (hb : VExact p.val (b^2) β)
    (hj : JExact ((a/b)^2) (α-β) (α-β-D))
    (hd : 0 ≤ D) (hu : 0 ≤ u) (hc : min α β ≤ w p) (hc' : 0 ≤ min α β)
    (hp : D ≤ (α+β)/4 + u*w p) :
    Pair p a b (-(1+u)*w p) := by
  have hh := hj.of_pow (two p)
  rw [Nat.cast_ofNat, sub_sub] at hh
  have va := ha.of_pow (by decide)
  have vb := hb.of_pow (by decide)
  rw [Nat.cast_ofNat] at va vb
  have hw := w_bounds p
  have hmin : square.padMin a b = min α β / 2 := by
    rw [padMin,va.padVal,vb.padVal, min_div_div_right (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [n]
  have hg : -(1+u)*w p - min α β / 2 ≤ min (-square.vd p.val)
      (square.vd p.val - square.wild p.val - (D+w p) + |(α-β)/2|/square.n) := by
    rw [show square.vd p.val = w p from rfl, show square.wild p.val = w p from rfl,
      show (square.n:ℝ) = 2 by norm_num [Shape.n]]
    have ht : (α+β)/4 ≤ min α β / 2 + |(α-β)/2|/2 := by
      rcases le_total α β with h|h
      · rw [min_eq_left h]; linarith [neg_le_abs ((α-β)/2)]
      · rw [min_eq_right h]; linarith [le_abs_self ((α-β)/2)]
    refine le_min ?_ ?_ <;> linarith [mul_nonneg hu hw.1]
  exact ⟨_,_,.inactive hh (by linarith) hg, .inactive hh.neg (by linarith) hg,
    by linarith, by linarith⟩

lemma atC (hm : 4 ≤ m) (hc : JExact (y^2-x^2) m (m-1))
    (hx : JExact x 0 (0-1)) (ha : a^2=y+x) (hb : b^2=y-x) (hu : 0 ≤ u) :
    Pair p a b (-(1+u)*w p) := by
  have hw := w_bounds p
  have hh := mul_nonneg hu hw.1
  rcases hc.peel_sq hx (show VExact p.val 2 (w p) from VExact.two) (by linarith)
    (by linarith) with ⟨h1,h2⟩ | ⟨h2,h1⟩ <;>
    rw [← ha] at h2 <;> rw [← hb] at h1 <;>
    apply zero_pair h2.val h1.val (by rw [div_pow]; exact h2.div_loss h1)
      (by norm_num) hu _ (le_min (by linarith) (by linarith)) (by linarith)
  · exact min_le_left ..
  · exact min_le_right ..

structure Conditions (n : ℕ) (r u : ℝ) (A J C : ℕ) : Prop where
  sum : PrimitiveSum A J C
  rate : Rate n r
  c : Full 4 C
  a : Full 2 A
  cost : 0 ≤ u
  orderA : ∀ p : Nat.Primes, p.val ∣ A →
    n ≤ A.factorization p.val ∨
    (p.val = 2 ∧ ((7 ≤ A.factorization p.val ∧
      (r-0.264)*(A.factorization p.val:ℝ) ≤ u) ∨ r*(A.factorization p.val:ℝ) ≤ u))
  orderJ : ∀ p : Nat.Primes, p.val ∣ J → 2 ≤ J.factorization p.val ∨ (p.val = 2 ∧ 1/2 ≤ u)

variable {X Y : ℤ}

lemma weak (hY : Y.natAbs = J) (hj : 0 < J) (hy : y^2 = Y)
    (h : p.val ∣ J → 2 ≤ J.factorization p.val ∨ (p.val = 2 ∧ 1/2 ≤ u))
    (hu : 0 ≤ u) :
    JBound y 0 (-w p - u*w p) := by
  have hh := int_exact p hY hj
  rw [← hy] at hh
  have hw := w_bounds p
  have hpos := mul_nonneg hu hw.1
  by_cases hd : p.val ∣ J
  · have hh' := hh.of_pow (two p)
    rw [Nat.cast_ofNat] at hh'
    apply hh'.bound.mono (by positivity)
    rcases h hd with hg|⟨hp,hg⟩
    · linarith [show (2:ℝ) ≤ J.factorization p.val by exact_mod_cast hg]
    · rw [show w p=1 by simp [w,hp]]
      have hm := p.property.factorization_pos_of_dvd hj.ne' hd
      linarith [show (1:ℝ) ≤ J.factorization p.val by exact_mod_cast hm]
  rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero] at hh
  have h0 : JExact (y^2) 0 (0-0) := by
    rw [hy] at hh ⊢
    rw [sub_zero]
    exact (JBound.intCast Y).exact hh.val
  exact (h0.of_pow (two p)).bound.mono (by simp) (by linarith)

lemma ratio (hx : JBound x 0 (-w p)) (hy : JBound y 0 (-w p - u*w p))
    (hu : 0 ≤ u) (ha : VExact p.val (y+x) 0) (hb : VExact p.val (y-x) 0) :
    JExact ((y+x)/(y-x)) (0-0) (0-0-u*w p) := by
  have hw := w_bounds p
  have hp := mul_nonneg hu hw.1
  have h₂ := (JBound.natCast (p:=p.val) 2).exact (two p)
  rw [Nat.cast_ofNat] at h₂
  have j := (h₂.bound.mul hx).div ((hy.sub_min hx).exact hb)
  have h : JBound (2*x/(y-x)) 0 (0-0-u*w p) := by
    apply j.mono (by linarith)
    simp only [min_def]
    split_ifs <;> linarith
  have ht := h.add (JExact.one.bound.mono le_rfl (by linarith))
  rw [show 2*x/(y-x)+1=(y+x)/(y-x) by field_simp [hb.ne]; ring] at ht
  exact ht.exact (ha.div hb)

lemma localPair (h : Conditions n r u A J C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) (ha : a^2=y+x) (hb : b^2=y-x) :
    Pair p a b (r*(A.factorization p.val:ℝ) - (1+u)*w p) := by
  have hw := w_bounds p
  have hu := h.cost
  have hw' := mul_nonneg hu hw.1
  have ha' := weak (p:=p) hX h.sum.a_pos hx (u:=0) (by
    exact fun hd => .inl (h.a _ p.property hd)) (le_refl _)
  rw [zero_mul, sub_zero] at ha'
  have hj := weak (p:=p) hY h.sum.b_pos hy (h.orderJ p) hu
  have hc := int_exact p (X := Y-X) (by omega) h.sum.c_pos
  rw [Int.cast_sub, ← hy, ← hx] at hc
  by_cases pc : p.val ∣ C
  · have za : ¬p.val ∣ A := by
      intro d
      exact p.property.not_dvd_one (h.sum.ac.gcd_eq_one ▸ Nat.dvd_gcd d pc)
    have he := int_exact p hX h.sum.a_pos
    rw [← hx] at he
    rw [Nat.factorization_eq_zero_of_not_dvd za, Nat.cast_zero] at he ⊢
    rw [mul_zero, zero_sub, ← neg_mul]
    apply atC (by exact_mod_cast h.c _ p.property pc) hc _ ha hb hu
    exact (ha'.exact (by simpa using he.val.of_pow (by decide))).mono (by linarith)
  rw [Nat.factorization_eq_zero_of_not_dvd pc,Nat.cast_zero,sq_sub_sq] at hc
  obtain ⟨va,vb⟩ := unit_factors hc.val (hj.val.add ha'.val) (hj.val.sub ha'.val)
  have fallback (he : r * (A.factorization p.val:ℝ) ≤ u*w p)
      (hn : JBound y 0 (-w p)) :
      Pair p a b (r*(A.factorization p.val:ℝ) - (1+u)*w p) := by
    have jet := ratio ha' (u:=0) (by simpa using hn) le_rfl va vb
    simp only [← ha,← hb] at va vb jet
    obtain ⟨f,g,hf,hg,hh,hfg⟩ := zero_pair va vb (u:=0)
      (by rw [div_pow]; exact jet) (by simp) le_rfl (by simpa using hw.1) (by simp) (by linarith)
    exact ⟨f,g,hf,hg,hh,by linarith⟩
  by_cases pa : p.val ∣ A
  · have zj : ¬p.val ∣ J := by
      intro d
      exact p.property.not_dvd_one (h.sum.ab.gcd_eq_one ▸ Nat.dvd_gcd pa d)
    have hn := weak (p:=p) hY h.sum.b_pos hy (u:=0) (by
      exact fun hd => (zj hd).elim) (le_refl _)
    rw [zero_mul,sub_zero] at hn
    have go {s : ℝ} {k : ℕ} (rate : Rate k s) (hm : k ≤ A.factorization p.val)
        (he : (r-s)*(A.factorization p.val:ℝ) ≤ u*w p) :
        Pair p a b (r*(A.factorization p.val:ℝ) - (1+u)*w p) := by
      have hin : DegreeSix.Input p x (A.factorization p.val) := by
        have ht := int_exact p hX h.sum.a_pos
        rw [← hx] at ht
        have ht' : (7:ℝ) ≤ A.factorization p.val := by exact_mod_cast rate.start.trans hm
        refine ⟨by positivity, ?_⟩
        rw [max_eq_right (by linarith)]
        simpa using ht.of_pow (two p)
      have near := hin.two_div ((hn.sub ha').exact vb)
      have eq : 2*x/(y-x)=(a/b)^2-1 := by
        rw [div_pow,ha,hb]
        field_simp [vb.ne]
        ring
      rw [eq] at near
      obtain ⟨f,g,hf,hg,hfg⟩ := both rate (by exact_mod_cast hm : (k:ℝ) ≤ A.factorization p.val)
        (near.mono le_rfl (le_max_right ..))
      simp only [← ha,← hb] at va vb
      have hm0 : square.padMin a b = 0 := by
        rw [padMin,(va.of_pow (by decide)).padVal,(vb.of_pow (by decide)).padVal]
        simp
      exact ⟨f,g,hf,hg,by linarith,by linarith⟩
    rcases h.orderA p pa with hm|⟨hp,hp'⟩
    · exact go h.rate hm (by simpa using hw')
    have ew : w p = 1 := by simp [w,hp]
    rcases hp' with ⟨hm,he⟩|he
    · exact go seven hm (by simpa [ew] using he)
    · exact fallback (by simpa [ew] using he) hn
  rw [Nat.factorization_eq_zero_of_not_dvd pa,Nat.cast_zero,mul_zero,zero_sub,← neg_mul]
  have jet := ratio ha' hj hu va vb
  simp only [← ha,← hb] at va vb jet
  exact zero_pair va vb (by rw [div_pow]; exact jet) (by linarith) hu
    (by simpa using hw.1) (by simp) (by linarith)

end Quartic
