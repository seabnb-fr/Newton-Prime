import Forward
open Finset Enumeration Binary
namespace Channel

def pairs (N u p : ℕ) :=
  ((range (N+1)) ×ˢ (range (N+1))).filter fun z =>
    z.1%2 = 1 ∧ 1 ≤ z.2 ∧ u = z.1^2 * p^z.2

def extra (N u p : ℕ) : F := ((pairs N u p).erase (1,1)).card

def delta (P : Prop) [Decidable P] : F := if P then 1 else 0

def raw (u : ℕ) : F :=
  if u%2 = 1 then
    ∑ a ∈ range (u+1), ∑ b ∈ range (u+1),
      if a%2=1 ∧ 0 < b then
        delta (a^2+4*b^2=u) + delta (a^2+2*b^2=u) +
          delta (2*b ≤ a ∧ a^2=u+2*b^2)
      else 0
  else 0

def parity (N : ℕ) := ∀ u ≤ N, raw u =
  ∑ p ∈ range (N+1), if Nat.Prime p ∧ p%2=1 then ((pairs N u p).card : F) else 0

def small (N u : ℕ) : F :=
  ∑ p ∈ range (N+1), if p ∈ Sieve.sieve N.sqrt ∧ p%2=1 then extra N u p else 0

def large (N u p : ℕ) : F :=
  if N.sqrt < p ∧ Nat.Prime p ∧ p%2=1 then extra N u p else 0

def prepared (N u : ℕ) : F :=
  if u ≤ N then raw u + delta (u=2) - small N u else 0

theorem separate (N u p : ℕ) (h : 1 ≤ N) :
    ((pairs N u p).card : F) = delta (u=p) + extra N u p := by
  have e : (1,1) ∈ pairs N u p ↔ u=p := by simp [pairs,show 0 < N by omega]
  by_cases eq : u=p
  · have c := card_erase_add_one (e.mpr eq)
    unfold extra
    rw [← c,Nat.cast_add,Nat.cast_one,add_comm]
    simp [delta,eq]
  unfold extra
  rw [Finset.erase_eq_of_not_mem (mt e.mp eq)]
  simp [delta,eq]

theorem split (N u : ℕ) (h : 1 ≤ N) (hu : u ≤ N) (H : parity N) :
    prepared N u = delta (Nat.Prime u) + ∑ p ∈ range (N+1), large N u p := by
  have part (p : ℕ) :
      (if Nat.Prime p ∧ p%2=1 then ((pairs N u p).card : F) else 0) =
      (if u=p then delta (Nat.Prime u ∧ u%2=1) else 0) +
      (if p ∈ Sieve.sieve N.sqrt ∧ p%2=1 then extra N u p else 0) + large N u p := by
    simp only [separate N u p h,Sieve.correct]
    unfold large
    by_cases e : u=p
    · subst u
      by_cases a : Nat.Prime p <;> by_cases b : p%2=1 <;> by_cases c : p ≤ N.sqrt <;>
        simp [delta,a,b,c,show N.sqrt < p ↔ ¬p ≤ N.sqrt from lt_iff_not_ge _ _]
    by_cases a : Nat.Prime p <;> by_cases b : p%2=1 <;> by_cases c : p ≤ N.sqrt <;>
      simp [delta,e,a,b,c,show N.sqrt < p ↔ ¬p ≤ N.sqrt from lt_iff_not_ge _ _]
  have two : delta (Nat.Prime u ∧ u%2=1) + delta (u=2) = delta (Nat.Prime u) := by
    by_cases e : u=2
    · subst u; decide
    by_cases p : Nat.Prime u
    · have a := p.eq_two_or_odd.resolve_left e
      simp [delta,p,e,a]
    simp [delta,e,p]
  rw [prepared,if_pos hu,H u hu]
  simp_rw [part]
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq,if_pos (mem_range.mpr (by omega : u < N+1))]
  unfold small
  rw [← two]
  abel

variable {B n : ℕ}
def loc (k : ℕ) (j : Fin n) (i : Fin B) := k*(n*B)+j.val*B+i.val

def contains (k : ℕ) (s : Block (Fin B) (Fin n)) (p : ℕ) :=
  ∃ j : Fin n, ∃ i ∈ s j, loc k j i = p
instance (k p : ℕ) (s : Block (Fin B) (Fin n)) : Decidable (contains k s p) := by
  unfold contains
  infer_instance

theorem bounds (k : ℕ) (j : Fin n) (i : Fin B) :
    k*(n*B) ≤ loc k j i ∧ loc k j i < (k+1)*(n*B) := by
  have z := Nat.mul_le_mul_right B j.isLt
  rw [Nat.succ_mul] at z
  unfold loc
  rw [Nat.succ_mul]
  omega

theorem membership (N k p : ℕ) (b : 0 < B) (d : 0 < n) :
    contains k (Forward.target N B n k) p ↔
      p/(n*B)=k ∧ p ≤ N ∧ Nat.Prime p := by
  have w := Nat.mul_pos d b
  constructor
  · rintro ⟨j,i,hi,rfl⟩
    obtain ⟨l,r⟩ := bounds k j i
    exact ⟨Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul w).mpr r))
      ((Nat.le_div_iff_mul_le w).mpr l),(mem_filter.mp hi).2⟩
  rintro ⟨rfl,le,pr⟩
  let j : Fin n := ⟨p%(n*B)/B,(Nat.div_lt_iff_lt_mul b).mpr (Nat.mod_lt p w)⟩
  let i : Fin B := ⟨p%(n*B)%B,Nat.mod_lt _ b⟩
  have e : loc (p/(n*B)) j i = p := by
    unfold loc j i
    dsimp
    rw [mul_comm (p/(n*B)),mul_comm (p%(n*B)/B),add_assoc,Nat.div_add_mod,Nat.div_add_mod]
  refine ⟨j,i,mem_filter.mpr ⟨mem_univ _,?_⟩,e⟩
  unfold loc at e
  rw [e]
  exact ⟨le,pr⟩
end Channel
