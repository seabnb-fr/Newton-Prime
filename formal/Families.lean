import Full
import Replication
open Binary Arithmetic Replication
namespace Families
theorem one (f : Seq) : Z f 1 = f 0 + f 1 := by
  simpa using Binary.odd f 0
theorem three (f : Seq) : Z f 3 = f 0 + f 1 + (f 2 + f 3) := by
  rw [show 3=2*1+1 by decide,Binary.odd,one]
theorem five (f : Seq) : Z f 5 = f 0 + f 1 + (f 4 + f 5) := by
  rw [show 5=2*(2*1)+1 by decide,Binary.odd,Binary.even,one]
theorem evenZero (j a : ℕ) (p : 2 ≤ j) : indicator (2^j+2*a) = 0 := by
  have high := Nat.pow_le_pow_right (n:=2) (by decide) p
  have d : 2 ∣ 2^j := dvd_pow_self _ (by omega)
  have np : ¬Nat.Prime (2^j+2*a) := by
    intro pr
    rcases pr.eq_two_or_odd with h|h <;> omega
  simp [indicator,np]
theorem composite (m d k a : ℕ) (big : 1 < m) (mod : 2^d ≡ 1 [MOD m])
    (div : m ∣ 2+a) (hi : m < 2^(d*k+1)+a) : indicator (2^(d*k+1)+a) = 0 := by
  have g : 2^(d*k+1) ≡ 2 [MOD m] := by
    rw [pow_succ,pow_mul]
    simpa using (mod.pow k).mul_right 2
  have v := ((g.add_right a).dvd_iff dvd_rfl).mpr div
  have np : ¬ Nat.Prime (2^(d*k+1)+a) := by
    intro h
    rcases h.eq_one_or_self_of_dvd _ v with z|z <;> omega
  simp [indicator,np]
theorem unitFamily (j : ℕ) (p : 2 ≤ j) :
    Z indicator (2^j+1) = indicator (2^j+1) := by
  have high := Nat.pow_le_pow_right (n:=2) (by decide) p
  rw [jump _ _ _ (by omega),one,one]
  have z : indicator 0 = 0 := by decide
  have u : indicator 1 = 0 := by decide
  simp [z,u,show indicator (2^j) = 0 from evenZero j 0 p]
theorem fiveFamily (k : ℕ) (hk : 1 ≤ k) : Z indicator (2^(6*k+1)+5) = 1 := by
  have p : 7 ≤ 6*k+1 := by omega
  have high := Nat.pow_le_pow_right (n:=2) (by decide) p
  have a := composite 3 6 k 1 (by decide) (by decide) (by decide) (by omega)
  have b := composite 7 6 k 5 (by decide) (by decide) (by decide) (by omega)
  have c := evenZero (6*k+1) 0 (by omega)
  have d := evenZero (6*k+1) 2 (by omega)
  rw [jump _ _ _ (by omega),five,five]
  have u : indicator (2^(6*k+1)+0) = 0 := c
  rw [a,b,u,show indicator (2^(6*k+1)+4) = 0 from d]
  decide
theorem threeFamily (k : ℕ) (hk : 1 ≤ k) : Z indicator (2^(4*k+1)+3) = 0 := by
  have p : 5 ≤ 4*k+1 := by omega
  have high := Nat.pow_le_pow_right (n:=2) (by decide) p
  have a := composite 3 4 k 1 (by decide) (by decide) (by decide) (by omega)
  have b := composite 5 4 k 3 (by decide) (by decide) (by decide) (by omega)
  have c := evenZero (4*k+1) 0 (by omega)
  have d := evenZero (4*k+1) 1 (by omega)
  rw [jump _ _ _ (by omega),three,three]
  have u : indicator (2^(4*k+1)+0) = 0 := c
  rw [a,b,u,show indicator (2^(4*k+1)+2) = 0 from d]
  decide
end Families
