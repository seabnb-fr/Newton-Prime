import Channel
open Finset Enumeration Binary Channel Forward
namespace Syndromes
variable {B n N : ℕ}

def applyAt (N u k : ℕ) (s : Block (Fin B) (Fin n)) : F :=
  ∑ p ∈ range (N+1), if u ≤ N ∧ N.sqrt < p ∧ p%2=1 ∧ contains k s p
    then extra N u p else 0

theorem before (t u p : ℕ) (size : n*B ≤ 8*N.sqrt)
    (hu : u ≤ N) (endpt : u < (t+1)*(n*B)) (hp : N.sqrt < p)
    (nonzero : extra N u p ≠ 0) : p/(n*B) < t := by
  have ne : ((pairs N u p).erase (1,1)).Nonempty := by
    by_contra e
    exact nonzero (by unfold extra; rw [not_nonempty_iff_eq_empty.mp e]; simp)
  obtain ⟨⟨a,e⟩,h⟩ := ne
  obtain ⟨diff,m⟩ := mem_erase.mp h
  obtain ⟨odd,pos,eq⟩ := (mem_filter.mp m).2
  have l : p/(n*B)*(n*B) ≤ p := Nat.div_mul_le_self _ _
  exact (later size hp l endpt eq hu odd pos (by
    by_cases ha : a = 1
    · exact Or.inr fun he => diff (Prod.ext ha he)
    exact Or.inl ha)).2

theorem bit (t : ℕ) (j : Fin n) (i : Fin B) (size : n*B ≤ 8*N.sqrt)
    (h : 1 ≤ N) (H : parity N) :
    prepared N (loc t j i) = delta (i ∈ target N B n t j) +
      ∑ k ∈ range t, applyAt N (loc t j i) k (target N B n k) := by
  let u := loc t j i
  have mem : i ∈ target N B n t j ↔ u ≤ N ∧ Nat.Prime u := by
    simp [target,primesAt,u,loc]
  change prepared N u = _ + ∑ k ∈ range t, applyAt N u k (target N B n k)
  by_cases hu : u ≤ N
  · rw [Channel.split N u h hu H]
    apply congrArg₂ (· + ·)
    · simp [delta,mem,hu]
    unfold applyAt
    rw [sum_comm (s:=range t)]
    apply sum_congr rfl
    intro p pm
    have le : p ≤ N := Nat.le_of_lt_succ (mem_range.mp pm)
    have b : 0 < B := Nat.zero_lt_of_lt i.isLt
    have d : 0 < n := Nat.zero_lt_of_lt j.isLt
    simp only [membership N _ p b d,le,hu,true_and,large]
    by_cases cond : N.sqrt < p ∧ Nat.Prime p ∧ p%2=1
    · obtain ⟨hp,pr,odd⟩ := cond
      simp only [hp,pr,odd,true_and,and_true,if_true,sum_ite_eq]
      by_cases nz : extra N u p = 0
      · simp [nz]
      rw [if_pos (mem_range.mpr (before t u p size hu (bounds t j i).2 hp nz))]
    split
    · contradiction
    symm
    apply sum_eq_zero
    intro k _
    split
    · next q => exact (cond ⟨q.1,q.2.2.2,q.2.1⟩).elim
    rfl
  simp [prepared,delta,mem,hu,applyAt]

variable {C : Type} [AddCommGroup C] [Module F C]
def data (weights : Fin B → C) (N t : ℕ) (j : Fin n) : C :=
  ∑ i, prepared N (loc t j i) • weights i
def send (weights : Fin B → C) (N k : ℕ) (s : Block (Fin B) (Fin n)) (t : ℕ) (j : Fin n) : C :=
  ∑ i, applyAt N (loc t j i) k s • weights i

theorem encoding (weights : Fin B → C) (size : n*B ≤ 8*N.sqrt)
    (h : 1 ≤ N) (H : parity N) (t : ℕ) :
    data weights N t = (fun s => ∑ i ∈ s, weights i) ∘ target N B n t +
      ∑ k ∈ range t, send weights N k (target N B n k) t := by
  funext j
  simp only [data,bit t j _ size h H,add_smul,sum_smul,sum_add_distrib,
    Pi.add_apply,Function.comp_apply,sum_apply,send]
  congr 1
  · simp [delta,ite_smul,← sum_filter]
  exact sum_comm

theorem enumerate (weights : Fin B → C) (R : ℕ)
    (ok : Transfer.LightCorrect (fun s => ∑ i ∈ s, weights i) R)
    (b : 0 < B) (d : 0 < n) (size : n*B ≤ 8*N.sqrt) (h : 1 ≤ N) (H : parity N) :
    let out := output (fun s => ∑ i ∈ s, weights i) R (data weights N)
      (Certified.total N (n*B)) (fun k (j : Fin n) => Certified.recovered N k j) (send weights N)
    let l := assemble B (n*B) n out (N/(n*B)+1)
    l.Sorted (· < ·) ∧ ∀ x, x ∈ l ↔ x ≤ N ∧ Nat.Prime x :=
  Certified.scanWithCounts N R b d _ ok _ _ (encoding weights size h H)

variable {K : Type} [Field K] [CharP K 2] [Module F K]
def moments (x : Fin B → K) (R : ℕ) (i : Fin B) (r : Fin R) := x i ^ (2*r.val+1)

omit [Module F K] in
theorem momentDecoder (x : Fin B → K) (R : ℕ)
    (inj : Function.Injective x) (nz : ∀ i, x i ≠ 0) :
    Transfer.LightCorrect (fun s => ∑ i ∈ s, moments x R i) R := by
  have eq : (fun s => ∑ i ∈ s, moments x R i) = Transfer.oddCode x R := by
    funext s r
    simp [sum_apply,moments,Transfer.oddCode]
  rw [eq]
  exact Transfer.oddCorrect R x inj nz

theorem oddScan (x : Fin B → K) (R : ℕ)
    (inj : Function.Injective x) (nz : ∀ i, x i ≠ 0)
    (b : 0 < B) (d : 0 < n) (size : n*B ≤ 8*N.sqrt) (h : 1 ≤ N) (H : parity N) :
    let weights := moments x R
    let out := output (fun s => ∑ i ∈ s, weights i) R (data weights N)
      (Certified.total N (n*B)) (fun k (j : Fin n) => Certified.recovered N k j) (send weights N)
    let l := assemble B (n*B) n out (N/(n*B)+1)
    l.Sorted (· < ·) ∧ ∀ u, u ∈ l ↔ u ≤ N ∧ Nat.Prime u :=
  enumerate (moments x R) R (momentDecoder x R inj nz) b d size h H
end Syndromes
