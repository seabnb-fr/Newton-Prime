import FixedRanks
import Scales
open Binary Scales
namespace Period
theorem transform (f : Seq) (d : ℕ) :
    (∀ n, f (n+2^d) = f n) ↔ ∀ m, 2^d ≤ m → Z f m = 0 := by
  constructor
  · intro p m hm
    have e : shift f (2^d) = f := funext p
    have h := phase f d (m-2^d)
    rw [e,Nat.sub_add_cancel hm] at h
    exact (add_left_cancel (show Z f (m-2^d)+Z f m = Z f (m-2^d)+0 by rw [← h,add_zero]))
  intro h
  have e : Z (shift f (2^d)) = Z f := by
    funext t
    rw [phase,h (t+2^d) (by omega),add_zero]
  intro n
  exact (inv (shift f (2^d)) n).symm.trans ((congrArg (fun g => Z g n) e).trans (inv f n))

theorem finite (f : Seq) :
    (∃ d : ℕ, ∀ n, f (n+2^d) = f n) ↔ (Function.support (Z f)).Finite := by
  constructor
  · rintro ⟨d,h⟩
    apply (Set.finite_Iio (2^d)).subset
    exact fun m hm => lt_of_not_ge (fun ge => hm ((transform f d).mp h m ge))
  intro h
  obtain ⟨M,hi⟩ := h.bddAbove
  refine ⟨M,(transform f M).mpr ?_⟩
  intro m hm
  by_contra nz
  have a : m ≤ M := hi (show m ∈ Function.support (Z f) from nz)
  have := Nat.lt_two_pow_self (n:=M)
  omega

theorem recurrence (f : Seq) (aper : ¬ Full.PeriodicTail f) (N : ℕ) (x : F) :
    ∃ k ≥ N, f k = x := by
  by_contra! h
  apply aper
  refine ⟨N,1,by decide,fun n hn => ?_⟩
  have two : ∀ a b c : F, a ≠ c → b ≠ c → a = b := by decide
  exact two _ _ x (h _ (by omega)) (h _ hn)

theorem oddBoth (N : ℕ) (x : F) : ∃ k ≥ N, Z Arithmetic.indicator (2*k+1) = x :=
  recurrence _ (Full.oddAperiodic (Z Arithmetic.indicator) (Or.inr rfl)) N x
end Period
