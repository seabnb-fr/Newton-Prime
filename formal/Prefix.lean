import Scan
import Sieve
open Finset Enumeration
namespace Certified

def below (N e : ℕ) := (range (min e (N+1))).filter (Sieve.keep (Sieve.sieve N.sqrt))

theorem memBelow (N e x : ℕ) : x ∈ below N e ↔ x < e ∧ x ≤ N ∧ Nat.Prime x := by
  rw [below,mem_filter,mem_range,lt_min_iff,Nat.lt_succ_iff,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun h => Sieve.test N x _ (Sieve.correct _) h

def total (N W k : ℕ) := (below N ((k+1)*W)).card - (below N (k*W)).card

theorem exactCount (N B n k : ℕ) (b : 0 < B) :
    total N (n*B) k = weight (fun j : Fin n => primesAt B (n*B) N k j.val) := by
  let W := n*B
  have sub : below N (k*W) ⊆ below N ((k+1)*W) := by
    intro x h
    rw [memBelow] at *
    rw [Nat.add_mul,one_mul]
    exact ⟨by omega,h.2⟩
  unfold total weight
  rw [← card_sdiff sub,← card_sigma]
  symm
  apply card_bij (fun a _ => k*W+a.1.val*B+a.2.val)
  · rintro ⟨j,i⟩ h
    have u := (mem_filter.mp (mem_sigma.mp h).2).2
    have l := Nat.mul_le_mul_right B j.isLt
    rw [Nat.succ_mul] at l
    simp only [mem_sdiff,memBelow,Nat.add_mul,one_mul]
    dsimp [W] at *
    exact ⟨⟨by omega,u⟩,by omega⟩
  · rintro ⟨j,i⟩ _ ⟨r,s⟩ _ eq
    dsimp only at eq
    have aux (a d : Fin n) (h : a.val < d.val) : a.val*B+B ≤ d.val*B := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right B h
    have hj : j = r := by
      apply Fin.ext
      rcases lt_trichotomy j.val r.val with lt|e|gt
      · have := aux _ _ lt; omega
      · exact e
      · have := aux _ _ gt; omega
    subst r
    have hi : i = s := Fin.ext (by omega)
    subst s
    rfl
  · intro x h
    simp only [mem_sdiff,memBelow,Nat.add_mul,one_mul] at h
    obtain ⟨⟨lt,le,p⟩,nh⟩ := h
    have lo : k*W ≤ x := by exact Nat.le_of_not_gt fun l => nh ⟨l,le,p⟩
    let y := x-k*W
    let j : Fin n := ⟨y/B,(Nat.div_lt_iff_lt_mul b).mpr (show y < W by unfold y; omega)⟩
    let i : Fin B := ⟨y%B,Nat.mod_lt _ b⟩
    have pos : k*W+j.val*B+i.val = x := by
      change k*W+y/B*B+y%B=x
      rw [mul_comm (y/B),add_assoc,Nat.div_add_mod]
      unfold y
      omega
    refine ⟨⟨j,i⟩,mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,pos⟩
    change k*W+j.val*B+i.val ≤ N ∧ Nat.Prime (k*W+j.val*B+i.val)
    rw [pos]
    exact ⟨le,p⟩
end Certified
