import Full
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
open Finset Binary Arithmetic Ranks
namespace Bias
def bit (x : F) : ℝ := if x = 1 then 1 else 0
def g (k : ℕ) := Z indicator (2*k+1)
def lane (r m : ℕ) := Z (fun j => indicator (4*j+r)) m
def signedTerm (m : ℕ) := (2*bit (lane 1 m)-1)*bit (lane 3 m)
def count (n : ℕ) := ∑ k ∈ range n, bit (g k)
def bias (n : ℕ) := ∑ m ∈ range n, signedTerm m

theorem lanes (m : ℕ) : g (2*m) = lane 1 m ∧ g (2*m+1) = 1+(lane 1 m + lane 3 m) := by
  unfold g lane
  rw [(Full.split _).2,(Full.split (2*m+1)).2,Binary.even,Binary.odd,Binary.add]
  simp only [oddSeq,if_neg (show ¬(2*m)%2=1 by omega),zero_add,
    if_pos (show (2*m+1)%2=1 by omega),show ∀ j : ℕ, 2*(2*j)+1=4*j+1 by intro j;omega,
    show ∀ j : ℕ, 2*(2*j+1)+1=4*j+3 by intro j;omega]
  exact ⟨trivial,trivial⟩

theorem pairIdentity (m : ℕ) : bit (g (2*m))+bit (g (2*m+1)) = 1+signedTerm m := by
  rw [(lanes m).1,(lanes m).2,signedTerm]
  have truth (a b : F) : bit a + bit (1+(a+b)) = 1+(2*bit a-1)*bit b := by
    have vals : ∀ x : F, x = 0 ∨ x = 1 := by decide
    rcases vals a with rfl|rfl <;> rcases vals b with rfl|rfl <;>
      simp only [bit,zero_add,add_zero,show (1:F)+1=0 by decide,if_pos rfl,if_neg zero_ne_one] <;> norm_num
  exact truth _ _

theorem evenCount (m : ℕ) : count (2*m) = m + bias m := by
  induction m with
  | zero => simp [count,bias]
  | succ m ih =>
    rw [Nat.mul_succ]
    unfold count bias at *
    rw [sum_range_succ,sum_range_succ,ih,sum_range_succ,Nat.cast_succ]
    linarith [pairIdentity m]

theorem remainder (n : ℕ) : |count n - (n:ℝ)/2 - bias (n/2)| ≤ 1/2 := by
  let m := n/2
  change |count n - (n:ℝ)/2 - bias m| ≤ 1/2
  rcases (show n = 2*m ∨ n = 2*m+1 by unfold m;omega) with h|h
  · rw [h,evenCount]
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have step : count (2*m+1) = count (2*m) + bit (g (2*m)) := sum_range_succ _ _
  rw [h,step,evenCount]
  push_cast
  unfold bit
  split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

-- Epsilon formulation of asymptotic density one half, with denominators cleared.
def half : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
  |count n - (n:ℝ)/2| ≤ ε*n
def cancellation : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
  |bias m| ≤ ε*m

theorem criterion : half ↔ cancellation := by
  constructor
  · intro h ε p
    obtain ⟨K,hK⟩ := h (ε/2) (by linarith)
    refine ⟨K,fun m hm => ?_⟩
    have t := hK (2*m) (by omega)
    rw [evenCount] at t
    push_cast at t
    rw [show (m:ℝ)+bias m-2*m/2=bias m by ring] at t
    linarith
  intro h ε p
  obtain ⟨K,hK⟩ := h ε p
  obtain ⟨M,hM⟩ := exists_nat_gt (1/ε)
  refine ⟨2*K+M,fun n hn => ?_⟩
  have r := abs_le.mp (remainder n)
  have s := abs_le.mp (hK (n/2) (by omega))
  have a : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  have b : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  have t := (div_lt_iff₀ p).mp (hM.trans_le a)
  have u := mul_le_mul_of_nonneg_left b p.le
  exact abs_le.mpr ⟨by linarith,by linarith⟩

open Filter Topology
theorem densityLimit :
    Tendsto (fun n : ℕ => count n / (n:ℝ)) atTop (𝓝 (1/2 : ℝ)) ↔ cancellation := by
  rw [← criterion,Metric.tendsto_atTop]
  have scale (n : ℕ) (h : 0 < (n:ℝ)) :
      dist (count n / (n:ℝ)) (1/2) = |count n - (n:ℝ)/2| / n := by
    rw [Real.dist_eq,show count n / (n:ℝ)-1/2=(count n-(n:ℝ)/2)/n by
      field_simp; ring_nf; simp,abs_div,abs_of_pos h]
  constructor
  · intro h ε p
    obtain ⟨K,t⟩ := h ε p
    refine ⟨K+1,fun n hn => ?_⟩
    have q : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have u := t n (by omega)
    rw [scale n q] at u
    exact ((div_lt_iff₀ q).mp u).le
  intro h ε p
  obtain ⟨K,t⟩ := h (ε/2) (by linarith)
  refine ⟨K+1,fun n hn => ?_⟩
  have q : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [scale n q,div_lt_iff₀ q]
  exact (t n (by omega)).trans_lt (mul_lt_mul_of_pos_right (by linarith) q)
end Bias
