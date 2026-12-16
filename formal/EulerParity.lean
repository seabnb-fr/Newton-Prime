import Syndromes
open Finset Binary Channel
namespace EulerParity

def squares (N u : ℕ) := ∑ a ∈ range (N+1), if a%2=1 ∧ u=a^2 then 1 else 0

def powers (N p : ℕ) (f : ℕ → ℕ) (u : ℕ) :=
  ∑ e ∈ range (N+1), if 1 ≤ e ∧ p^e ∣ u then f (u/p^e) else 0

def expand (N : ℕ) : List ℕ → ℕ → ℕ
  | [] => squares N
  | p :: ps => fun u => expand N ps u + 2*powers N p (expand N ps) u

def half (N : ℕ) : List ℕ → ℕ → ℕ
  | [] => fun _ => 0
  | p :: ps => fun u => half N ps u + powers N p (expand N ps) u

theorem integer (N : ℕ) (ps : List ℕ) (u : ℕ) :
    expand N ps u = squares N u + 2*half N ps u := by
  induction ps with
  | nil => simp [expand,half]
  | cons p ps ih => simp only [expand,half,ih]; omega

theorem reduction (N p : ℕ) (ps : List ℕ) (u : ℕ) :
    (powers N p (expand N ps) u : F) = (powers N p (squares N) u : F) := by
  unfold powers
  rw [Nat.cast_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  split
  · rw [integer,Nat.cast_add,Nat.cast_mul,show ((2:ℕ):F)=0 by decide,zero_mul,add_zero]
  rfl

theorem single (N p u : ℕ) (pos : 0 < p) :
    powers N p (squares N) u = (pairs N u p).card := by
  unfold pairs
  rw [card_filter, sum_product,sum_comm]
  unfold powers
  apply sum_congr rfl
  intro e _
  rw [squares,ite_sum_zero]
  apply sum_congr rfl
  intro a _
  have eq : u = a^2*p^e ↔ p^e ∣ u ∧ u/p^e = a^2 := by
    constructor
    · rintro rfl
      exact ⟨dvd_mul_left _ _,Nat.mul_div_cancel _ (pow_pos pos _)⟩
    rintro ⟨dv,h⟩
    rw [← h,Nat.div_mul_cancel dv]
  simp only [eq]
  split_ifs <;> first | rfl | tauto

theorem coefficient (N u : ℕ) (ps : List ℕ) (nd : ps.Nodup) (pos : ∀ p ∈ ps, 0 < p) :
    (half N ps u : F) = ∑ p ∈ ps.toFinset, ((pairs N u p).card : F) := by
  induction ps with
  | nil => simp [half]
  | cons p ps ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,sum_insert (by simpa using ne),half,Nat.cast_add,
      ih nd (fun q h => pos q (by simp [h])),reduction,single _ _ _ (pos p (by simp)),add_comm]

def splitPrime (d p : ℕ) : Prop :=
  p%8=1 ∨ (d=0 ∧ p%8=5) ∨ (d=1 ∧ p%8=3) ∨ (d=2 ∧ p%8=7)
instance (d p : ℕ) : Decidable (splitPrime d p) := by unfold splitPrime; infer_instance

def primes (N : ℕ) := (range (N+1)).filter fun p => Nat.Prime p ∧ p%2=1
noncomputable def factors (N d : ℕ) := ((primes N).filter (splitPrime d)).toList

theorem component (N u d : ℕ) :
    (half N (factors N d) u : F) =
      ∑ p ∈ primes N, if splitPrime d p then ((pairs N u p).card : F) else 0 := by
  unfold factors
  rw [coefficient N u _ (nodup_toList _)]
  · simp [sum_filter]
  intro p h
  simp only [mem_toList,mem_filter,primes] at h
  exact h.1.2.1.pos

theorem combine (N u : ℕ) :
    (half N (factors N 0) u : F) + half N (factors N 1) u + half N (factors N 2) u =
    ∑ p ∈ range (N+1), if Nat.Prime p ∧ p%2=1 then ((pairs N u p).card : F) else 0 := by
  rw [component,component,component,← sum_add_distrib,← sum_add_distrib,← sum_filter]
  apply sum_congr rfl
  intro p hp
  have odd := (mem_filter.mp hp).2.2
  have twice (x : F) : x+x=0 := by revert x; decide
  rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with e|e|e|e <;>
    simp [splitPrime,e,twice]

def mark (P : Prop) [Decidable P] : ℕ := if P then 1 else 0
def reps (u : ℕ) :=
  if u%2=1 then
    ∑ a ∈ range (u+1), ∑ b ∈ range (u+1),
      if a%2=1 ∧ 0 < b then
        mark (a^2+4*b^2=u) + mark (a^2+2*b^2=u) +
          mark (2*b ≤ a ∧ a^2=u+2*b^2)
      else 0
  else 0

def normCount (N : ℕ) := ∀ u ≤ N,
  expand N (factors N 0) u + expand N (factors N 1) u + expand N (factors N 2) u =
  3*squares N u + 2*reps u

theorem castReps (u : ℕ) : (reps u : F) = raw u := by
  simp [reps,raw,mark,delta,Nat.cast_sum,apply_ite Nat.cast]

theorem parityFromNorm (N : ℕ) (norms : normCount N) : parity N := by
  intro u hu
  have t := norms u hu
  simp only [integer] at t
  have v : reps u = half N (factors N 0) u + half N (factors N 1) u +
      half N (factors N 2) u := by omega
  rw [← castReps,v,Nat.cast_add,Nat.cast_add,combine]

open Enumeration Syndromes
variable {K : Type} [Field K] [CharP K 2] [Module F K] {N B n : ℕ}
theorem fromNorm (x : Fin B → K) (R : ℕ)
    (inj : Function.Injective x) (nz : ∀ i, x i ≠ 0)
    (b : 0 < B) (d : 0 < n) (size : n*B ≤ 8*N.sqrt) (h : 1 ≤ N) (H : normCount N) :
    let weights := moments x R
    let out := output (fun s => ∑ i ∈ s, weights i) R (data weights N)
      (Certified.total N (n*B)) (fun k (j : Fin n) => Certified.recovered N k j) (send weights N)
    let l := assemble B (n*B) n out (N/(n*B)+1)
    l.Sorted (· < ·) ∧ ∀ u, u ∈ l ↔ u ≤ N ∧ Nat.Prime u :=
  oddScan x R inj nz b d size h (parityFromNorm N H)
end EulerParity
