import Zeta
import Newton
import Mathlib.Algebra.Module.BigOperators
open Binary Finset
namespace CarrySum

variable {C : Type} [AddCommGroup C] [Module F C]

def index (B i j r s : ℕ) := (B*i+r)+(B*j+s)

theorem split (B i j r s : ℕ) (b : 0 < B) :
    index B i j r s / B = i+j+(r+s)/B ∧ index B i j r s % B = (r+s)%B := by
  unfold index
  rw [Newton.carry B i j r s ((r+s)/B) ((r+s)%B) (Nat.div_add_mod _ _).symm]
  rw [add_comm, Nat.add_mul_div_left _ _ b, Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt (Nat.mod_lt _ b),zero_add,Nat.mod_mod]
  exact ⟨rfl,rfl⟩

def direct (B L q : ℕ) (f g : Seq) (w : ℕ → C) :=
  ∑ i ∈ range L, ∑ r ∈ range B, ∑ j ∈ range L, ∑ s ∈ range B,
    if index B i j r s / B = q then
      (f (B*i+r)*g (B*j+s)) • w (index B i j r s % B) else 0

def sliced (B L q : ℕ) (f g : Seq) (w : ℕ → C) :=
  ∑ r ∈ range B, ∑ s ∈ range B,
    (∑ i ∈ range L, ∑ j ∈ range L,
      if i+j+(r+s)/B=q then f (B*i+r)*g (B*j+s) else 0) • w ((r+s)%B)

theorem convolution (B L q : ℕ) (b : 0 < B) (f g : Seq) (w : ℕ → C) :
    direct B L q f g w = sliced B L q f g w := by
  unfold direct sliced
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_smul]
  apply sum_congr rfl
  intro i _
  rw [sum_smul]
  apply sum_congr rfl
  intro j _
  rw [(split B i j r s b).1,(split B i j r s b).2]
  split <;> simp
end CarrySum
