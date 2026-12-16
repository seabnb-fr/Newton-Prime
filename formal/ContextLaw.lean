import Greedy
open Finset
namespace ContextLaw
variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
variable {m : Q → ℕ} (r : ∀ p, I → Fin (m p))

def mask (x : ∀ p, Fin (m p)) := univ.filter fun i => ∀ p, x p ≠ r p i
def survivors (T : Finset I) := ∏ p, (m p - (T.image (r p)).card)

theorem product (T : Finset I) :
    (∑ x, if T ⊆ mask r x then (1:ℤ) else 0) = survivors r T := by
  let allowed (p : Q) := (T.image (r p))ᶜ
  have eq : univ.filter (fun x => T ⊆ mask r x) = Fintype.piFinset allowed := by
    ext x
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,allowed,mem_compl,mem_image]
    constructor
    · intro h p e
      obtain ⟨i,hi,z⟩ := e
      exact (mem_filter.mp (h hi)).2 p z.symm
    intro h i hi
    exact mem_filter.mpr ⟨mem_univ _,fun p e => h p ⟨i,hi,e.symm⟩⟩
  rw [sum_boole,eq,Fintype.card_piFinset]
  simp [allowed,card_compl,survivors]

theorem generating (z : ℤ) :
    ∑ x, z^(mask r x).card = ∑ T : Finset I, (survivors r T : ℤ)*(z-1)^T.card := by
  simp_rw [← product r,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm (s:=(univ : Finset (Finset I)))]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter]
  have e : univ.filter (fun T => T ⊆ mask r x) = (mask r x).powerset := by ext; simp
  rw [e]
  simpa [prod_const] using (prod_one_add (f:=fun _ => z-1) (mask r x))

theorem indicator (M A : Finset I) :
    (if A=M then (1:ℤ) else 0) =
    ∑ U ∈ (Mᶜ : Finset I).powerset, if M ∪ U ⊆ A then (-1:ℤ)^U.card else 0 := by
  by_cases h : M ⊆ A
  · rw [← sum_filter]
    have e : ((Mᶜ : Finset I).powerset.filter fun U => M ∪ U ⊆ A) = (A \ M).powerset := by
      ext U
      rw [mem_filter,mem_powerset,mem_powerset,union_subset_iff]
      constructor
      · exact fun g i hi => mem_sdiff.mpr ⟨g.2.2 hi,mem_compl.mp (g.1 hi)⟩
      intro g
      exact ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp (g hi)).2,h,
        fun i hi => (mem_sdiff.mp (g hi)).1⟩
    rw [e]
    have q := prod_one_add (f:=fun _ => (-1:ℤ)) (A \ M)
    simp only [prod_const] at q
    rw [← q]
    by_cases a : A=M
    · simp [a]
    have nz : (A \ M).card ≠ 0 := card_ne_zero.mpr (sdiff_nonempty.mpr (fun sub => a (Subset.antisymm sub h)))
    simp [a,zero_pow nz]
  have a : A ≠ M := by rintro rfl; exact h Subset.rfl
  simp [a,union_subset_iff,h]

theorem inversion (M : Finset I) :
    (∑ x, if mask r x = M then (1:ℤ) else 0) =
    ∑ U ∈ (Mᶜ : Finset I).powerset, (-1:ℤ)^U.card * survivors r (M ∪ U) := by
  simp_rw [indicator,← product r,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]

theorem totalWidth :
    (∑ x, (mask r x).card) = Fintype.card I * ∏ p, (m p - 1) := by
  have count (i : I) : ∑ x, (if i ∈ mask r x then (1:ℕ) else 0) = ∏ p, (m p - 1) := by
    have e := product r {i}
    simp [survivors] at e
    simp
    rw [← Nat.cast_prod] at e
    exact_mod_cast e
  have e (x : ∀ p, Fin (m p)) : (mask r x).card = ∑ i, if i ∈ mask r x then (1:ℕ) else 0 := by simp
  simp_rw [e]
  rw [sum_comm]
  simp_rw [count]
  simp

variable {X Y : Type} [Fintype X] [Fintype Y]
def freq (a : X → Finset I) (M : Finset I) := ∑ x, if a x=M then (1:ℕ) else 0
theorem convolution (a : X → Finset I) (b : Y → Finset I) (M : Finset I) :
    freq (fun x : X × Y => a x.1 ∩ b x.2) M =
    ∑ A : Finset I, ∑ B : Finset I, if A ∩ B = M then freq a A * freq b B else 0 := by
  have group {Z : Type} [Fintype Z] (f : Z → Finset I) (g : Finset I → ℕ) :
      ∑ z, g (f z) = ∑ A, freq f A * g A := by
    unfold freq
    simp_rw [sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm (s:=(univ : Finset (Finset I)))]
    simp
  unfold freq
  rw [Fintype.sum_prod_type,group a (fun A => ∑ y, if A ∩ b y=M then 1 else 0)]
  apply sum_congr rfl
  intro A _
  rw [group b (fun B => if A ∩ B=M then 1 else 0),mul_sum]
  simp [freq,mul_ite]
end ContextLaw
