import Counts
open Binary Arithmetic Ranks Equivalence Finset Module
namespace Full

def index (e : ℕ) : Option (Fin (2^(e+1))) → J (e+1)
  | none => .inr 0
  | some t => .inl (some ⟨⟨e+1,by omega⟩,t⟩)
theorem indexInj (e : ℕ) : Function.Injective (index e) := by
  intro x y h
  cases x <;> cases y <;> simp [index] at h ⊢
  exact h

theorem fixedRows (f : Seq) (hf : PrimeSeq f) (e : ℕ) :
    family f {e+2} = insert 0 (Set.range (basisRows f ∘ index e)) := by
  have two : 2 < 2^(e+2) :=
    lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  ext x
  constructor
  · rintro ⟨d,hd,t,ht,rfl⟩
    have eq : d = e+2 := hd
    subst d
    rcases (show ∃ u, t = 2*u ∨ t = 2*u+1 from ⟨t/2,by omega⟩) with ⟨u,h|h⟩
    · rw [h]
      obtain ⟨_,a,z|z⟩ := deep hf e u
      · exact .inl z
      exact .inr ⟨none,(z.trans a).symm⟩
    rw [h]
    rw [pow_succ _ (e+1)] at ht
    exact .inr ⟨some ⟨u,by omega⟩,rfl⟩
  rintro (z|⟨i,rfl⟩)
  · exact ⟨_,rfl,0,by omega,z.trans (deep hf e 0).1.symm⟩
  cases i with
  | none => exact ⟨_,rfl,2,two,(deep hf e 0).2.1.symm⟩
  | some i =>
    exact ⟨_,rfl,2*i.val+1,by rw [pow_succ _ (e+1)]; omega,rfl⟩

theorem fixedPrime (f : Seq) (hf : PrimeSeq f) (e : ℕ) :
    finrank F (space f {e+2}) = 2^(e+1)+1 ∧
    (family f {e+2}).ncard = 2^(e+1)+2 := by
  have a := principle _ (fun g => basisRows g ∘ index e)
    ((basisLI _).comp _ (indexInj e)) (fun g hg => fixedRows g hg e) f hf
  rw [Fintype.card_option,Fintype.card_fin] at a
  exact a

theorem distinct (f : Seq) (hf : PrimeSeq f) (d x y : ℕ)
    (hx : x < 2^d) (hy : y < 2^d) (ne : x ≠ y) :
    dec (oddSeq f) d x ≠ dec (oddSeq f) d y := by
  let i : Idx d := ⟨⟨d,by omega⟩,⟨x,hx⟩⟩
  let j : Idx d := ⟨⟨d,by omega⟩,⟨y,hy⟩⟩
  intro eq
  have e : i = j := (oddIndependent f hf d).injective eq
  exact ne (congrArg off e)
def PeriodicTail (f : Seq) := ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, f (n+T) = f n

theorem oddAperiodic (f : Seq) (hf : PrimeSeq f) : ¬ PeriodicTail (oddSeq f) := by
  rintro ⟨N,T,p,h⟩
  have lt : N+T < 2^(N+T) := Nat.lt_two_pow_self
  apply distinct f hf (N+T) (N+T) N lt (by omega) (by omega)
  funext n
  unfold dec
  rw [← add_assoc]
  exact h _ (by omega)

theorem aperiodic (f : Seq) (hf : PrimeSeq f) : ¬ PeriodicTail f := by
  rintro ⟨N,T,p,h⟩
  apply oddAperiodic f hf
  refine ⟨N,T,p,?_⟩
  intro n hn
  unfold oddSeq
  rw [show 2*(n+T)+1=2*n+1+T+T by omega,h _ (by omega),h _ (by omega)]

theorem infiniteKernel (f : Seq) (hf : PrimeSeq f) :
    (family f Set.univ).Infinite ∧ (family (oddSeq f) Set.univ).Infinite := by
  constructor
  · intro fin
    let k := (family f Set.univ).ncard
    have bound := Set.ncard_le_ncard (show family f {k+2} ⊆ family f Set.univ by
      rintro x ⟨d,_,t,ht,eq⟩
      exact ⟨d,Set.mem_univ _,t,ht,eq⟩) fin
    rw [(fixedPrime f hf k).2] at bound
    have a : k+1 < 2^(k+1) := Nat.lt_two_pow_self
    change 2^(k+1)+2 ≤ k at bound
    omega
  intro fin
  let k := (family (oddSeq f) Set.univ).ncard
  let g := fun i : Fin (2^k) => dec (oddSeq f) k i.val
  have inj : Function.Injective g := by
    intro x y eq
    exact Fin.ext (by_contra fun ne => distinct f hf k _ _ x.isLt y.isLt ne eq)
  have bound := Set.ncard_le_ncard (show Set.range g ⊆ family (oddSeq f) Set.univ by
    rintro x ⟨i,rfl⟩
    exact ⟨k,Set.mem_univ _,i.val,i.isLt,rfl⟩) fin
  rw [← Set.image_univ,Set.ncard_image_of_injective _ inj,Set.ncard_univ,Nat.card_eq_fintype_card,
    Fintype.card_fin] at bound
  exact not_le_of_gt (show k < 2^k from Nat.lt_two_pow_self) bound
end Full
