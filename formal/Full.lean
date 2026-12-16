import Mathlib.Tactic.FinCases
import Span
open Binary Arithmetic Ranks Equivalence Finset Module
namespace Full
variable {e : ℕ}
abbrev Forms (e : ℕ) := Option (Idx e)
def c : Forms e → ℕ
  | none => 1
  | some i => slope i
def r : Forms e → ℕ
  | none => 0
  | some i => bias i
theorem cp (i : Forms e) : 0 < c i := by
  cases i with
  | none => simp [c]
  | some i => exact pos i
theorem cr (i : Forms e) : (c i).Coprime (r i) := by
  cases i with
  | none => simp [c,r]
  | some i => exact prim i
theorem diff (i j : Forms e) (ne : i ≠ j) : c j*r i ≠ c i*r j := by
  cases i <;> cases j
  · contradiction
  · simp [c,r,bias]
  · simp [c,r,bias]
  exact ratios _ _ (by simpa using ne)
def pulse (i : ℕ) : Seq := fun n => if n = i then 1 else 0
theorem evenPrime (k : ℕ) : indicator (2*k) = pulse 1 k := by
  have iff : Nat.Prime (2*k) ↔ k = 1 := by
    constructor
    · intro p
      rcases p.eq_two_or_odd with h|h <;> omega
    rintro rfl
    decide
  simp [pulse,indicator,iff]
theorem delta (k : ℕ) : Z (pulse 0) k = 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · simp [hz,pulse]
    rw [Z,if_neg hz]
    have h : (fun j => pulse 0 (2*j) + if k%2=1 then pulse 0 (2*j+1) else 0) = pulse 0 := by
      funext j
      simp [pulse]
    rw [h,ih _ (by omega)]
theorem alt (k : ℕ) : Z (pulse 1) k = if k%2 = 1 then 1 else 0 := by
  rcases (show ∃ u, k = 2*u ∨ k = 2*u+1 from ⟨k/2,by omega⟩) with ⟨u,h|h⟩
  · rw [h,Binary.even]
    have a : (fun j => pulse 1 (2*j)) = fun _ => 0 := by
      funext j; simp [pulse,show 2*j ≠ 1 by omega]
    simp [a]
  rw [h,Binary.odd]
  have a : (fun j => pulse 1 (2*j) + pulse 1 (2*j+1)) = pulse 0 := by
    funext j; simp [pulse,show 2*j ≠ 1 by omega]
  rw [a,delta,if_pos (by omega)]
theorem split (k : ℕ) :
    Z indicator (2*k) = (if k%2 = 1 then 1 else 0) ∧
    Z indicator (2*k+1) = (if k%2 = 1 then 1 else 0) + Z (oddSeq indicator) k := by
  rw [Binary.even,Binary.odd,Binary.add]
  simp only [evenPrime,alt,oddSeq,and_self]
  exact ⟨trivial,rfl⟩
theorem origin (f : Seq) : dec f 0 0 = f := by funext n; simp [dec]
theorem first : dec indicator 1 0 = pulse 1 := by funext n; simp [dec,evenPrime]
theorem evenDeep (d t : ℕ) :
    dec indicator (d+2) (2*t) = (if t = 1 then pulse 0 else 0) ∧
    dec (Z indicator) (d+2) (2*t) = (if t%2 = 1 then ((fun _ => 1) : Seq) else 0) := by
  have id (n : ℕ) : 2^(d+2)*n+2*t = 2*(2*(2^d*n)+t) := by ring
  constructor
  · funext n
    unfold dec
    rw [id,evenPrime]
    have p : 0 < 2^d := Nat.pow_pos (by decide)
    have h : 2*(2^d*n)+t = 1 ↔ t = 1 ∧ n = 0 := by
      have g := Nat.le_mul_of_pos_left n p
      constructor
      · intro u; omega
      rintro ⟨rfl,rfl⟩; simp
    by_cases a : t = 1 <;> simp [pulse,h,a]
  funext n
  unfold dec
  rw [id,(split _).1,show (2*(2^d*n)+t)%2=t%2 by omega]
  split <;> rfl
abbrev J (e : ℕ) := Forms e ⊕ Fin 2
def basisRows (f : Seq) : J e → Seq
  | .inl none => f
  | .inl (some i) => piece f i
  | .inr i => if i = 0 then dec f 2 2 else dec f 1 0
theorem basisLI (e : ℕ) : LinearIndependent F (basisRows (e:=e) indicator) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have form (i : Forms e) (n) : basisRows indicator (.inl i) n = indicator (c i*n + r i) := by
    cases i with
    | none => simp [basisRows,c,r]
    | some i => rfl
  have d0 : dec indicator 2 2 = pulse 0 := (evenDeep 0 1).1
  have sum (n) :
      (∑ i : Forms e, a (.inl i)*indicator (c i*n+r i)) +
        (a (.inr 0)*pulse 0 n + a (.inr 1)*pulse 1 n) = 0 := by
    have h := congrFun ha n
    rw [Fintype.sum_sum_type,Fin.sum_univ_two] at h
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,form,Pi.zero_apply] at h
    simpa [basisRows,d0,first] using h
  have zero := independent (ι:=Forms e) c r cp cr diff (fun i => a (.inl i)) 1 (by
    intro n hn
    simpa [pulse,show n ≠ 0 by omega,show n ≠ 1 by omega] using sum n)
  rintro (i|i)
  · exact zero i
  fin_cases i
  · simpa [zero,pulse] using sum 0
  · simpa [zero,pulse] using sum 1
end Full
