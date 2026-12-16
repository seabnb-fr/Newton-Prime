import Replication
open Finset Replication Binary Arithmetic
namespace BoundedCube
noncomputable def ord (m : ℕ) := orderOf (2 : ZMod m)
def moduli (w d : ℕ) := (range (2^w+2*d)).filter fun m => 3 ≤ m ∧ m%2=1
noncomputable def stride (w d : ℕ) := (moduli w d).lcm ord

theorem divides (w d : ℕ) :
    stride w d ∣ (Ico 1 (2^w+2*d)).lcm id := by
  apply Finset.lcm_dvd
  intro m hm
  obtain ⟨mb,lo,odd⟩ := mem_filter.mp hm
  rw [mem_range] at mb
  have cop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr ⟨m/2,by omega⟩
  have t : ord m ∣ m.totient := by
    apply orderOf_dvd_of_pow_eq_one
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient cop)
  have ht := Nat.totient_pos.mpr (by omega : 0 < m)
  have lt := Nat.totient_le m
  exact t.trans (Finset.dvd_lcm (f:=id) (mem_Ico.mpr ⟨ht,lt.trans_lt mb⟩))

theorem positive (w d : ℕ) : 0 < stride w d := by
  apply Nat.pos_of_ne_zero
  intro e
  have z := divides w d
  rw [e,zero_dvd_iff,Finset.lcm_eq_zero_iff] at z
  obtain ⟨x,hx,h⟩ := z
  have := (mem_Ico.mp hx).1
  change x = 0 at h
  omega

theorem positions (E L d : ℕ) (e : 2 ≤ E) (p : 0 < L) :
    ∃ M : Finset ℕ, M.card = d ∧ ∀ i ∈ M, E ≤ i ∧ i < E+d*L ∧ L ∣ i-1 := by
  let f := fun j => 1+((E-2)/L+1+j)*L
  have rise : StrictMono f := by
    intro x y lt
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left lt _) p) _
  refine ⟨(range d).image f,by rw [card_image_of_injective _ rise.injective,card_range],?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have a := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self ((E-2)/L))
  have b := Nat.div_mul_le_self (E-2) L
  have c := Nat.mul_le_mul_right L (mem_range.mp hj)
  rw [Nat.succ_mul] at a c
  unfold f
  refine ⟨?_,?_,by simp⟩ <;> simp only [add_mul,one_mul] <;> omega

theorem exclude (w d E t : ℕ) (lo : t < 2^w) (high : 2^w+2*d < 2^E)
    (J : Finset ℕ) (non : J.Nonempty) (cap : J.card ≤ d)
    (ok : ∀ i ∈ J, E ≤ i ∧ stride w d ∣ i-1) (ep : 2 ≤ E) :
    ¬ Nat.Prime (t+value J) := by
  obtain ⟨i,hi⟩ := non
  have big : 2^E ≤ value J := (Nat.pow_le_pow_right (by decide : 0 < 2) (ok i hi).1).trans
    (single_le_sum (f:=fun a => 2^a) (fun _ _ => Nat.zero_le _) hi)
  have jp : 0 < J.card := card_pos.mpr ⟨i,hi⟩
  intro prime
  have ev : 2 ∣ value J := dvd_sum fun j hj => dvd_pow_self _ (by have := (ok j hj).1; omega)
  have odd := prime.eq_two_or_odd.resolve_left (by omega)
  let m := t+2*J.card
  have mem : m ∈ moduli w d := by
    simp only [moduli,mem_filter,mem_range,m]
    omega
  have step (j : ℕ) (hj : j ∈ J) : (2:ZMod m)^j = 2 := by
    have q := (ok j hj).1
    have dv : ord m ∣ j-1 := (Finset.dvd_lcm (f:=ord) mem).trans (ok j hj).2
    obtain ⟨k,hk⟩ := dv
    rw [show j = ord m*k+1 by omega,pow_succ,pow_mul,ord,pow_orderOf_eq_one,one_pow,one_mul]
  have div : m ∣ t+value J := by
    rw [← Nat.modEq_zero_iff_dvd,← ZMod.natCast_eq_natCast_iff]
    have eq : (value J : ZMod m) = J.card * (2:ZMod m) := by
      unfold value
      rw [Nat.cast_sum]
      calc
        _ = ∑ _j ∈ J, (2:ZMod m) := sum_congr rfl fun j hj => by simpa using step j hj
        _ = _ := by simp
    rw [Nat.cast_add,eq,Nat.cast_zero,mul_comm (J.card:ZMod m)]
    simpa only [m,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self m
  rcases prime.eq_one_or_self_of_dvd m div with e|e <;> unfold m at e <;> omega

theorem bounded (w d E : ℕ) (large : 2^w+2*d < 2^E) (ep : 2 ≤ E) :
    ∃ M : Finset ℕ, M.card = d ∧ (∀ i ∈ M, E ≤ i ∧ i < E+d*stride w d) ∧
    ∀ S : Finset ℕ, (∀ i ∈ S, i < w) → ∀ A ⊆ M,
      primes (S ∪ A) = primes S ∧ Z indicator (value (S ∪ A)) = Z indicator (value S) := by
  obtain ⟨M,card,ok⟩ := positions E _ d ep (positive w d)
  refine ⟨M,card,fun i hi => ⟨(ok i hi).1,(ok i hi).2.1⟩,?_⟩
  intro S low A sub
  have eq : primes (S ∪ A) = primes S := by
    ext T
    simp only [primes,mem_filter,mem_powerset]
    refine ⟨?_,fun h => ⟨h.1.trans subset_union_left,h.2⟩⟩
    rintro ⟨ht,pr⟩
    refine ⟨?_,pr⟩
    by_contra ns
    let J := T \ S
    have jm : J ⊆ M := fun i hi => sub ((mem_union.mp (ht (mem_sdiff.mp hi).1)).resolve_left
      (mem_sdiff.mp hi).2)
    have val : value T = value (T ∩ S) + value J := by
      unfold value J
      rw [← sum_union (by simp [disjoint_left]; aesop : Disjoint (T ∩ S) (T \ S))]
      congr 1
      ext i
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    rw [val] at pr
    exact exclude w d E _ (valBound _ _ (fun i hi => low i (mem_inter.mp hi).2)) large J
      (sdiff_nonempty.mpr ns) ((card_le_card jm).trans_eq card)
      (fun i hi => ⟨(ok i (jm hi)).1,(ok i (jm hi)).2.2⟩) ep pr
  exact ⟨eq,by rw [viaPrimes,viaPrimes,eq]⟩
end BoundedCube
