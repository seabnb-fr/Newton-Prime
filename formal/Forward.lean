import Guarded
open Finset Enumeration Transfer
namespace Forward

theorem later {N W i t p a e u : ℕ} (size : W ≤ 8*N.sqrt)
    (large : N.sqrt < p) (source : i*W ≤ p) (dest : u < (t+1)*W)
    (rep : u = a^2*p^e) (cap : u ≤ N) (odd : a%2=1)
    (pos : 1 ≤ e) (extra : a ≠ 1 ∨ e ≠ 1) :
    e = 1 ∧ i < t := by
  have ap : 1 ≤ a^2 := Nat.one_le_pow _ _ (by omega)
  have ep : e = 1 := by
    by_contra ne
    have h := Nat.pow_le_pow_right (show 0 < p by omega) (show 2 ≤ e by omega)
    have r := Nat.le_mul_of_pos_left (p^e) ap
    have l : p^2 ≤ N := h.trans (r.trans (rep ▸ cap))
    exact (Nat.not_le_of_lt large) (Nat.le_sqrt'.mpr l)
  have amin : 3 ≤ a := by omega
  have m : 9*p ≤ u := by
    rw [rep,ep,pow_one]
    exact Nat.mul_le_mul_right p (Nat.pow_le_pow_left amin 2)
  refine ⟨ep,?_⟩
  by_contra! h
  have f := Nat.mul_le_mul_right W h
  rw [Nat.add_mul,one_mul] at dest
  omega

variable {B n N : ℕ} {C : Type} [AddCommGroup C]
def target (N B n k : ℕ) : Block (Fin B) (Fin n) :=
  fun j => primesAt B (n*B) N k j.val

def event (N W i t : ℕ) := ∃ p a e u : ℕ,
  N.sqrt < p ∧ i*W ≤ p ∧ u < (t+1)*W ∧ u = a^2*p^e ∧ u ≤ N ∧
  a%2=1 ∧ 1 ≤ e ∧ (a ≠ 1 ∨ e ≠ 1)

theorem triangular (L t : ℕ) (size : n*B ≤ 8*N.sqrt)
    (send : ℕ → Block (Fin B) (Fin n) → ℕ → Fin n → C)
    (support : ∀ i, send i (target N B n i) t ≠ 0 → event N (n*B) i t)
    (complete : ∀ i, L ≤ i → send i (target N B n i) t = 0) :
    ∑ i ∈ range L, send i (target N B n i) t =
    ∑ i ∈ range t, send i (target N B n i) t := by
  let f := fun i => send i (target N B n i) t
  change ∑ i ∈ range L, f i = ∑ i ∈ range t, f i
  calc
    _ = ∑ i ∈ range (L+t), f i := by
      apply sum_subset (range_mono (by omega : L ≤ L+t))
      intro i _ h
      exact complete i (by simpa using h)
    _ = _ := by
      symm
      apply sum_subset (range_mono (by omega : t ≤ L+t))
      intro i _ h
      by_contra nz
      obtain ⟨p,a,e,u,hp,hi,hu,eq,cap,odd,pos,ex⟩ := support i nz
      exact h (mem_range.mpr (later size hp hi hu eq cap odd pos ex).2)

theorem scan (R L : ℕ) (b : 0 < B) (d : 0 < n) (size : n*B ≤ 8*N.sqrt)
    (A : Finset (Fin B) → C) (ok : LightCorrect A R)
    (data : ℕ → Fin n → C) (send : ℕ → Block (Fin B) (Fin n) → ℕ → Fin n → C)
    (support : ∀ t i, send i (target N B n i) t ≠ 0 → event N (n*B) i t)
    (complete : ∀ t i, L ≤ i → send i (target N B n i) t = 0)
    (identity : ∀ t, data t = A ∘ target N B n t +
      ∑ i ∈ range L, send i (target N B n i) t) :
    let out := output A R data (Certified.total N (n*B)) (fun k j => Certified.recovered N k j) send
    let l := assemble B (n*B) n out (N/(n*B)+1)
    l.Sorted (· < ·) ∧ ∀ x, x ∈ l ↔ x ≤ N ∧ Nat.Prime x := by
  apply Certified.scanWithCounts N R b d A ok data send
  intro t
  rw [identity t,triangular L t size send (support t) (complete t)]
  rfl
end Forward
