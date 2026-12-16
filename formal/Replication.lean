import Zeta
import Separation
import Mathlib.FieldTheory.Finite.Basic
open Finset Binary Arithmetic
namespace Replication
theorem avoid (B H : ℕ) :
    ∃ e ≥ H, B < 2^e ∧ ∀ t < B, ¬ Nat.Prime (2^e + t) := by
  let L := ∏ t ∈ range B, Nat.totient (t+2)
  have pl : 0 < L := prod_pos fun _ _ => Nat.totient_pos.mpr (by omega)
  let e := L*(H+B+3)+1
  have large : H+B+3 ≤ L*(H+B+3) := Nat.le_mul_of_pos_left _ pl
  have eh : H+B+3 < e := by unfold e; omega
  have big : e < 2^e := Nat.lt_two_pow_self
  refine ⟨e,by omega,by omega,?_⟩
  intro t ht p
  have tw : 2 ∣ 2^e := dvd_pow_self _ (by omega)
  have od := p.eq_two_or_odd.resolve_left (by omega)
  have cop : Nat.Coprime 2 (t+2) :=
    Nat.coprime_two_left.mpr ⟨(t+2)/2,by omega⟩
  have dv : Nat.totient (t+2) ∣ L := dvd_prod_of_mem _ (mem_range.mpr ht)
  obtain ⟨u,hu⟩ := dvd_mul_of_dvd_left dv (H+B+3)
  have mod : 2^e ≡ 2 [MOD t+2] := by
    unfold e
    rw [hu,pow_succ,pow_mul]
    simpa using ((Nat.ModEq.pow_totient cop).pow u).mul_right 2
  have div : t+2 ∣ 2^e + t := by
    apply ((mod.add_right t).dvd_iff dvd_rfl).mpr
    rw [add_comm]
  rcases p.eq_one_or_self_of_dvd (t+2) div with z|z <;> omega
theorem jump (f : Binary.Seq) (e r : ℕ) (h : r < 2^e) :
    Z f (2^e+r) = Z f r + Z (fun j => f (2^e+j)) r := by
  have id := digit f e r h (2*0+1)
  rw [Binary.odd] at id
  simp [dec] at id
  have cancel (a b : F) : a + (a+b) = b := by revert a b; decide
  rw [← id,cancel]
def value (S : Finset ℕ) := ∑ e ∈ S, 2^e
theorem valBound (S : Finset ℕ) (e : ℕ) (h : ∀ i ∈ S, i < e) : value S < 2^e := by
  have sub : S ⊆ range e := fun _ hi => mem_range.mpr (h _ hi)
  have sum : ∑ i ∈ range e, 2^i < (2:ℕ)^e := by
    clear h sub
    induction e with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,pow_succ]
      omega
  exact lt_of_le_of_lt (sum_le_sum_of_subset sub) sum
theorem expand (f : Binary.Seq) (S : Finset ℕ) :
    Z f (value S) = ∑ T ∈ S.powerset, f (value T) := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · let m := S.max' ne
      have hm : m ∈ S := max'_mem _ _
      let A := S.erase m
      have ma : m ∉ A := by simp [A]
      have sub : A ⊂ S := erase_ssubset hm
      have bound := valBound A m (by
        intro j hj
        obtain ⟨n,k⟩ := mem_erase.mp hj
        exact lt_of_le_of_ne (le_max' S j k) n)
      have eq : S = insert m A := (insert_erase hm).symm
      rw [eq,show value (insert m A) = 2^m + value A by simp [value,ma],
          jump _ _ _ bound,ih A sub,ih A sub,powerset_insert]
      rw [sum_union]
      · congr 1
        rw [sum_image]
        · apply sum_congr rfl
          intro t ht
          have mt : m ∉ t := fun z => ma ((mem_powerset.mp ht) z)
          simp [value,sum_insert mt]
        intro a ha b hb ab
        have aa : m ∉ a := fun z => ma ((mem_powerset.mp ha) z)
        have bb : m ∉ b := fun z => ma ((mem_powerset.mp hb) z)
        simpa [aa,bb] using congrArg (fun t => Finset.erase t m) ab
      rw [disjoint_left]
      intro t ht h
      obtain ⟨u,_,rfl⟩ := mem_image.mp h
      exact ma ((mem_powerset.mp ht) (mem_insert_self _ _))
    rw [not_nonempty_iff_eq_empty.mp ne]
    simp [value]
def primes (S : Finset ℕ) := S.powerset.filter fun T => Nat.Prime (value T)
theorem viaPrimes (S : Finset ℕ) :
    Z indicator (value S) = ∑ _T ∈ primes S, (1 : F) := by
  rw [expand]
  simp [primes,sum_filter,indicator]
noncomputable def nextBit (k : ℕ) := (avoid (2^k) k).choose
theorem nextGe (k) : k ≤ nextBit k := (avoid (2^k) k).choose_spec.1
theorem extend (k : ℕ) (S : Finset ℕ) (low : ∀ i ∈ S, i < k) :
    primes (insert (nextBit k) S) = primes S := by
  ext T
  simp only [primes,mem_filter,mem_powerset]
  constructor
  · rintro ⟨sub,pr⟩
    by_cases h : nextBit k ∈ T
    · have l : ∀ i ∈ T.erase (nextBit k), i < k := by
        intro i hi
        obtain ⟨ne,m⟩ := mem_erase.mp hi
        exact low i ((mem_insert.mp (sub m)).resolve_left ne)
      have v : value T = 2^(nextBit k) + value (T.erase (nextBit k)) := by
        unfold value
        exact (add_sum_erase _ _ h).symm
      rw [v] at pr
      exact ((avoid (2^k) k).choose_spec.2.2 _ (valBound _ _ l) pr).elim
    exact ⟨fun i hi => (mem_insert.mp (sub hi)).resolve_left (by rintro rfl; contradiction),pr⟩
  exact fun h => ⟨h.1.trans (subset_insert _ _),h.2⟩
noncomputable def width (H : ℕ) : ℕ → ℕ
  | 0 => H
  | n+1 => nextBit (width H n)+1
noncomputable def bit (H n : ℕ) := nextBit (width H n)
theorem growth (H : ℕ) : StrictMono (width H) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [width]
  exact Nat.lt_succ_of_le (nextGe _)
theorem rising (H : ℕ) : StrictMono (bit H) := by
  intro i j h
  have g := (growth H) (Nat.succ_lt_succ h)
  simp only [width,Nat.add_lt_add_iff_right] at g
  exact g
theorem replicate (H : ℕ) (S J : Finset ℕ) (lo : ∀ i ∈ S, i < H) :
    primes (S ∪ J.image (bit H)) = primes S ∧
    Z indicator (value (S ∪ J.image (bit H))) = Z indicator (value S) := by
  suffices eq : primes (S ∪ J.image (bit H)) = primes S by
    exact ⟨eq,by rw [viaPrimes,viaPrimes,eq]⟩
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases h : J.Nonempty
    · let m := J.max' h
      have hm : m ∈ J := max'_mem _ _
      let A := J.erase m
      have sub : A ⊂ J := erase_ssubset hm
      have eq : J = insert m A := (insert_erase hm).symm
      have high : H ≤ width H m := (growth H).monotone (Nat.zero_le m)
      rw [eq,image_insert,union_insert]
      apply Eq.trans _ (ih A sub)
      apply extend
      intro i hi
      rcases mem_union.mp hi with a|a
      · exact lt_of_lt_of_le (lo i a) high
      obtain ⟨j,hj,rfl⟩ := mem_image.mp a
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      have lt : j < m := lt_of_le_of_ne (le_max' J j mem) ne
      have g := (growth H).monotone (Nat.succ_le_of_lt lt)
      rw [width] at g
      exact g
    simp [not_nonempty_iff_eq_empty.mp h]
theorem anchored (H d : ℕ) : ∃ M : Finset ℕ, M.card = d ∧ (∀ i ∈ M, H ≤ i) ∧
    ∀ S : Finset ℕ, (∀ i ∈ S, i < H) → ∀ A ⊆ M,
      primes (S ∪ A) = primes S ∧ Z indicator (value (S ∪ A)) = Z indicator (value S) := by
  refine ⟨(range d).image (bit H),by rw [card_image_of_injective _ (rising H).injective,card_range],?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact le_trans (show H ≤ width H j from (growth H).monotone (Nat.zero_le j)) (nextGe _)
  intro S lo A sub
  let J := (range d).filter fun j => bit H j ∈ A
  have e : J.image (bit H) = A := by
    ext x
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hj).2
    intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub h)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,h⟩,rfl⟩
  rw [← e]
  exact replicate H S J lo
end Replication
