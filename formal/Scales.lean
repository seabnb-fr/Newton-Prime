import Full
import Replication
open Binary Arithmetic Finset
namespace Scales
def shift (f : Seq) (k : ℕ) : Seq := fun n => f (n+k)
theorem cancel (x y : F) : x + (x+y) = y := by revert x y; decide
theorem pascal (f : Seq) (n : ℕ) : Z f (n+1) = Z f n + Z (shift f 1) n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    let k := n/2
    rcases (show n = 2*k ∨ n = 2*k+1 by unfold k; omega) with e|e
    · rw [e,Binary.odd,Binary.even,Binary.even,Binary.add]
      rfl
    have lt : k < n := by omega
    rw [e,show 2*k+1+1=2*(k+1) by omega,Binary.even,ih _ lt,Binary.odd,Binary.odd,← Binary.add,← Binary.add]
    congr 1
    funext j
    unfold shift
    dsimp only
    rw [show 2*(j+1)=2*j+1+1 by omega,add_assoc (f _),cancel]
theorem phase (f : Seq) (d t : ℕ) : Z (shift f (2^d)) t = Z f t + Z f (t+2^d) := by
  induction d generalizing f t with
  | zero => rw [pow_zero,pascal,cancel]
  | succ d ih =>
    have e : shift f (2^(d+1)) = shift (shift f (2^d)) (2^d) := by
      funext n
      simp only [shift,pow_succ]
      congr 1
      omega
    rw [e,ih,ih,ih]
    rw [show t+2^d+2^d=t+2^(d+1) by rw [pow_succ]; omega,add_assoc,cancel]

def wheel (P : Finset ℕ) (H : ℕ) : Seq :=
  fun j => if ∀ p ∈ P, ¬p ∣ H+1+2*j then 1 else 0
theorem doubled (P : Finset ℕ) (d t : ℕ) :
    Z (wheel P (2^(d+2))) t =
      Z (wheel P (2^(d+1))) t + Z (wheel P (2^(d+1))) (t+2^d) := by
  rw [← phase]
  have e : wheel P (2^(d+2)) = shift (wheel P (2^(d+1))) (2^d) := by
    funext j
    unfold shift wheel
    rw [show 2^(d+2)+1+2*j=2^(d+1)+1+2*(j+2^d) by ring]
  rw [e]

def star (a b : Seq) := Z (fun i => Z a i * Z b i)
theorem join (P Q : Finset ℕ) (H : ℕ) :
    Z (wheel (P ∪ Q) H) = star (Z (wheel P H)) (Z (wheel Q H)) := by
  unfold star
  simp only [Binary.inv]
  apply congrArg Z
  funext j
  unfold wheel
  simp only [forall_mem_union]
  split_ifs <;> try simp
  all_goals tauto

def term (T : Finset ℕ) (H : ℕ) : Seq :=
  fun j => if ∀ p ∈ T, p ∣ H+1+2*j then 1 else 0
theorem expansion (P : Finset ℕ) (H t : ℕ) :
    Z (wheel P H) t = ∑ T ∈ P.powerset, Z (term T H) t := by
  rw [← Binary.sums]
  congr 1
  funext j
  let A := P.filter (fun p => p ∣ H+1+2*j)
  have e : P.powerset.filter (fun T => ∀ p ∈ T, p ∣ H+1+2*j) = A.powerset := by
    ext T
    simp only [mem_filter,mem_powerset,A,subset_iff]
    exact ⟨fun h p hp => ⟨h.1 hp,h.2 p hp⟩,fun h => ⟨fun p hp => (h hp).1,fun p hp => (h hp).2⟩⟩
  have empty : (∀ p ∈ P, ¬p ∣ H+1+2*j) ↔ A = ∅ := by simp [A,filter_eq_empty_iff]
  unfold term wheel
  rw [← sum_filter,e,sum_const,card_powerset,nsmul_eq_mul,mul_one]
  simp only [empty]
  by_cases z : A = ∅
  · simp [z]
  rw [if_neg z,Nat.cast_pow,CharP.cast_eq_zero F 2,zero_pow (by simpa using z)]

def small (H : ℕ) := (range ((2*H-1).sqrt+1)).filter (fun p => 2 < p ∧ Nat.Prime p)

theorem upperHalf (H j : ℕ) (large : 4 ≤ H) (even : 2 ∣ H) (low : 2*j < H) :
    wheel (small H) H j = indicator (H+1+2*j) := by
  let x := H+1+2*j
  have bound : x ≤ 2*H-1 := by unfold x; omega
  have l : H < x := by unfold x; omega
  have lt : (2*H-1).sqrt < H := Nat.sqrt_lt.mpr (by have := Nat.mul_le_mul_right H large; omega)
  have iff : (∀ p ∈ small H, ¬p ∣ x) ↔ Nat.Prime x := by
    constructor
    · intro h
      apply Classical.byContradiction
      intro np
      have m := Nat.minFac_sq_le_self (by omega : 0 < x) np
      have pr := Nat.minFac_prime (by omega : x ≠ 1)
      have dv := Nat.minFac_dvd x
      have g : 2 < x.minFac := by
        have := pr.two_le
        apply Nat.lt_of_not_ge
        intro p
        rw [show x.minFac = 2 by omega] at dv
        unfold x at dv
        omega
      exact h x.minFac (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_sqrt'.mpr (m.trans bound))),g,pr⟩) dv
    intro pr p hp dv
    obtain ⟨a,g,_⟩ := mem_filter.mp hp
    have := mem_range.mp a
    rcases pr.eq_one_or_self_of_dvd p dv with u|u <;> omega
  change (if ∀ p ∈ small H, ¬p ∣ x then (1:F) else 0) = indicator x
  simp only [iff,indicator]

theorem correctWindow (H t : ℕ) (large : 4 ≤ H) (even : 2 ∣ H) (low : 2*t < H) :
    Z (fun j => indicator (H+1+2*j)) t =
      ∑ T ∈ (small H).powerset, Z (term T H) t := by
  rw [← expansion]
  exact Equivalence.localZ _ _ t (fun j hj => (upperHalf H j large even (by omega)).symm)

theorem advance (H t : ℕ) (P : Finset ℕ) :
    Z (term P H) (t+1) = Z (term P H) t + Z (shift (term P H) 1) t := pascal _ _
end Scales
