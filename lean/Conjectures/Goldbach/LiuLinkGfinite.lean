import Conjectures.Goldbach.LiuLinkGfinite.Sound
import Conjectures.Goldbach.LiuLinkGfinite.Part42
import Conjectures.Goldbach.LiuLinkGfinite.Part43
import Conjectures.Goldbach.LiuLinkGfinite.Part44
import Conjectures.Goldbach.LiuLinkGfinite.Part45
import Conjectures.Goldbach.LiuLinkGfinite.Part46
import Conjectures.Goldbach.LiuLinkGfinite.Part47
import Conjectures.Goldbach.LiuLinkGfinite.Part48
import Conjectures.Goldbach.LiuLinkGfinite.Part49


namespace LiuCert

set_option maxHeartbeats 2000000 in
theorem full : Segment 2 50000550 := by
  exact (join (join (join (join (join (segment_of_good block0)
      (join (segment_of_good block1)
      (segment_of_good block2)))
      (join (segment_of_good block3)
      (join (segment_of_good block4)
      (segment_of_good block5))))
      (join (join (segment_of_good block6)
      (join (segment_of_good block7)
      (segment_of_good block8)))
      (join (segment_of_good block9)
      (join (segment_of_good block10)
      (segment_of_good block11)))))
      (join (join (join (segment_of_good block12)
      (join (segment_of_good block13)
      (segment_of_good block14)))
      (join (segment_of_good block15)
      (join (segment_of_good block16)
      (segment_of_good block17))))
      (join (join (segment_of_good block18)
      (join (segment_of_good block19)
      (segment_of_good block20)))
      (join (join (segment_of_good block21)
      (segment_of_good block22))
      (join (segment_of_good block23)
      (segment_of_good block24))))))
      (join (join (join (join (segment_of_good block25)
      (join (segment_of_good block26)
      (segment_of_good block27)))
      (join (segment_of_good block28)
      (join (segment_of_good block29)
      (segment_of_good block30))))
      (join (join (segment_of_good block31)
      (join (segment_of_good block32)
      (segment_of_good block33)))
      (join (segment_of_good block34)
      (join (segment_of_good block35)
      (segment_of_good block36)))))
      (join (join (join (segment_of_good block37)
      (join (segment_of_good block38)
      (segment_of_good block39)))
      (join (segment_of_good block40)
      (join (segment_of_good block41)
      (segment_of_good block42))))
      (join (join (segment_of_good block43)
      (join (segment_of_good block44)
      (segment_of_good block45)))
      (join (join (segment_of_good block46)
      (segment_of_good block47))
      (join (segment_of_good block48)
      (segment_of_good block49)))))))

end LiuCert

theorem Conjectures.Goldbach.LiuLinkGfinite : (by
  classical
  exact
    let cutoff : ℕ := 100000000
    let Initial := ∀ n : ℕ, 4≤n → n<cutoff → Even n → ∃ p : ℕ, p≤1093 ∧ p.Prime ∧ (n-p).Prime
    Initial) := by
  intro cutoff Initial
  intro n hn hu he
  change n < 100000000 at hu
  by_cases h : n = 4
  · subst n
    exact ⟨2, by omega, Nat.prime_two, Nat.prime_two⟩
  obtain ⟨k, hk⟩ := he
  obtain ⟨p, hp, hq, hr⟩ := LiuCert.full (k - 1) (by omega) (by omega) (by omega)
  rw [show 2 * (k - 1 + 1) = n by omega] at hr
  exact ⟨p, hp, hq, hr⟩
