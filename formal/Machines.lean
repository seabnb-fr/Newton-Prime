import FixedRanks
open Full Binary
namespace Automata

/-- A least-significant-digit first machine with zero padding.
The readout gives the output after consuming the remaining digits. -/
def Generated (f : Seq) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (start : Q) (step : Q → Bool → Q) (out : Q → Seq),
    f = out start ∧ ∀ q n, out q (2*n) = out (step q false) n ∧
                           out q (2*n+1) = out (step q true) n

theorem finiteKernel (f : Seq) (h : Generated f) : (family f Set.univ).Finite := by
  obtain ⟨Q,ft,q,step,out,rfl,g⟩ := h
  letI := ft
  apply (Set.finite_range out).subset
  rintro _ ⟨d,_,r,hr,rfl⟩
  induction d generalizing q r with
  | zero =>
    rw [show r = 0 by omega,origin]
    exact ⟨q,rfl⟩
  | succ d ih =>
    rw [pow_succ] at hr
    let u := r/2
    have hu : u < 2^d := by unfold u; omega
    rcases (show r = 2*u ∨ r = 2*u+1 by unfold u; omega) with e|e
    · have eq : dec (out q) (d+1) r = dec (out (step q false)) d u := by
        funext n
        unfold dec
        rw [show 2^(d+1)*n+r = 2*(2^d*n+u) by rw [e]; ring,(g _ _).1]
      rw [eq]
      exact ih _ (Set.mem_univ _) _ hu
    have eq : dec (out q) (d+1) r = dec (out (step q true)) d u := by
      funext n
      unfold dec
      rw [show 2^(d+1)*n+r = 2*(2^d*n+u)+1 by rw [e]; ring,(g _ _).2]
    rw [eq]
    exact ih _ (Set.mem_univ _) _ hu

theorem impossible (f : Seq) (h : PrimeSeq f) : ¬ Generated f ∧ ¬ Generated (Ranks.oddSeq f) :=
  ⟨fun a => (infiniteKernel f h).1 (finiteKernel _ a),
   fun a => (infiniteKernel f h).2 (finiteKernel _ a)⟩
end Automata
