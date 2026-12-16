import Zeta
import Separation
import Mathlib.LinearAlgebra.Dimension.RankNullity
open Finset Arithmetic Binary
namespace Ranks
abbrev Idx (e : ℕ) := Σ d : Fin (e+1), Fin (2^d.val)
variable {e : ℕ}
def depth (i : Idx e) := i.1.val
def off (i : Idx e) := i.2.val
def slope (i : Idx e) := 2^(depth i+1)
def bias (i : Idx e) := 2*off i+1
theorem pos (i : Idx e) : 0 < slope i := Nat.pow_pos (by decide)
theorem prim (i : Idx e) : Nat.Coprime (slope i) (bias i) :=
  Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ⟨off i,rfl⟩)
theorem idxExt (i j : Idx e) (h : depth i = depth j) (b : off i = off j) : i = j := by
  rcases i with ⟨d,r⟩
  rcases j with ⟨d',r'⟩
  have eq : d = d' := Fin.ext h
  subst d'
  exact congrArg (Sigma.mk d) (Fin.ext b)
theorem ratios (i j : Idx e) (ne : i ≠ j) : slope j * bias i ≠ slope i * bias j := by
  intro h
  have a := (prim i).dvd_of_dvd_mul_right (show slope i ∣ slope j * bias i by rw [h]; exact dvd_mul_right _ _)
  have b := (prim j).dvd_of_dvd_mul_right (show slope j ∣ slope i * bias j by rw [← h]; exact dvd_mul_right _ _)
  have eq := Nat.dvd_antisymm a b
  rw [eq] at h
  have same := Nat.eq_of_mul_eq_mul_left (pos j) h
  have de := Nat.pow_right_injective (by decide : 2 ≤ 2) eq
  unfold bias at same
  apply ne
  exact idxExt i j (by omega) (by omega)
theorem triangular (f : Seq) (n : ℕ) (h : ∀ j < n, f j = 0) : Z f n = f n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz]
    let k := n/2
    have lt : k < n := by unfold k; omega
    rcases (show n = 2*k ∨ n = 2*k+1 by unfold k; omega) with u|u
    · rw [u,Binary.even,ih k lt]
      intro j hj
      exact h _ (by omega)
    rw [u,Binary.odd,ih k lt]
    · rw [h (2*k) (by omega),zero_add]
    intro j hj
    rw [h (2*j) (by omega),h (2*j+1) (by omega),zero_add]
def piece (f : Seq) (i : Idx e) := dec f (depth i+1) (bias i)
theorem isolate (i : Idx e) : ∃ n, ∀ j : Idx e, off j ≤ off i →
    ∀ t ≤ bias j, indicator (slope j*n+t) = if j = i ∧ t = bias i then 1 else 0 := by
  obtain ⟨n,hn,p,h⟩ := separation slope bias pos prim ratios i 2
  refine ⟨n,?_⟩
  intro j hj t ht
  split
  · next g => rw [g.1,g.2]; simp [indicator,p]
  next g =>
    have np : ¬ Nat.Prime (slope j*n+t) := by
      intro pr
      have l := Nat.le_mul_of_pos_left n (pos j)
      have mod := pr.eq_two_or_odd.resolve_left (by omega)
      have sl : slope j = 2^(depth j)*2 := pow_succ _ _
      rw [sl,mul_assoc,← mul_assoc, mul_comm (2^depth j) 2,mul_assoc] at mod
      have tr : t = 2*(t/2)+1 := by omega
      have bound : off j < 2^(depth j) := j.2.isLt
      unfold bias at ht
      let k : Idx e := ⟨j.1,⟨t/2, by change t/2 < 2^(depth j); omega⟩⟩
      have bk : bias k = t := tr.symm
      have nk : k ≠ i := by
        intro eq
        have u : t = bias i := by rw [← bk,eq]
        have v : depth j = depth i := by rw [← eq]; rfl
        apply g
        refine ⟨idxExt j i v ?_,u⟩
        unfold bias at u
        omega
      obtain ⟨d,a,b,c⟩ := h k nk
      rw [bk] at b c
      have pr' : Nat.Prime (slope k*n+t) := pr
      rcases pr'.eq_one_or_self_of_dvd d c with eq|eq <;> omega
    simp [indicator,np]
theorem rankBoth (f : Seq) (hf : f = indicator ∨ f = Z indicator) (e : ℕ) :
    LinearIndependent F (piece (e:=e) f) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra! h
  let S := univ.filter (fun i => a i ≠ 0)
  obtain ⟨k,hk⟩ := h
  obtain ⟨i,hi,mx⟩ := exists_max_image S off ⟨k,by simp [S,hk]⟩
  obtain ⟨n,hn⟩ := isolate i
  let L : Seq → F := if f = indicator then fun v => v n else fun v => Z v n
  have separate (j) (hj : j ∈ S) : L (piece f j) = if j = i then 1 else 0 := by
    have hit := hn j (mx j hj)
    have er : indicator (slope j*n+bias j) = if j = i then 1 else 0 := by
      rw [hit _ le_rfl]
      by_cases eq : j = i <;> simp [eq]
    unfold L
    by_cases cond : f = indicator
    · simp only [if_pos cond]; rw [cond]; exact er
    · simp only [if_neg cond]
      rw [hf.resolve_left cond]
      unfold piece
      have lt : off j < 2^depth j := j.2.isLt
      rw [digit _ _ _ (by unfold bias; rw [pow_succ]; omega),triangular]
      · exact er
      intro t ht
      change indicator (slope j*n+t) = 0
      rw [hit t ht.le,if_neg]
      rintro ⟨rfl,rfl⟩
      omega
  have zeroSum : ∑ j, a j * L (piece f j) = 0 := by
    have v (x) : ∑ j, a j * piece f j x = 0 := by
      simpa [sum_apply] using congrFun ha x
    unfold L
    by_cases cond : f = indicator
    · simpa [cond] using v n
    · simp only [if_neg cond]
      have eq := sums univ (fun j x => a j * piece f j x) n
      simp only [v,Binary.zero,scale] at eq
      exact eq.symm
  rw [sum_eq_single i] at zeroSum
  · simp [separate i hi] at zeroSum
    exact (mem_filter.mp hi).2 zeroSum
  · intro j _ ne
    by_cases z : a j = 0
    · simp [z]
    simp [separate j (by simp [S,z]),ne]
  · simp
def oddSeq (f : Seq) : Seq := fun n => f (2*n+1)
def rows (f : Seq) (i : Idx e) := dec f (depth i) (off i)
theorem oddIndependent (f : Seq) (hf : f = indicator ∨ f = Z indicator) (e : ℕ) :
    LinearIndependent F (rows (e:=e) (oddSeq f)) := by
  have eq : rows (e:=e) (oddSeq f) = piece (e:=e) f := by
    funext i n
    unfold rows dec oddSeq piece dec bias
    congr 1
    rw [pow_succ]
    ring
  rw [eq]
  exact rankBoth f hf e
theorem cumulative (f : Seq) (hf : f = indicator ∨ f = Z indicator) (e : ℕ) :
    Module.finrank F (Submodule.span F (Set.range (rows (e:=e) (oddSeq f)))) =
      2^(e+1)-1 := by
  rw [finrank_span_eq_card (oddIndependent f hf e)]
  unfold Idx
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => 2^j)]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ _ (e+1),ih,pow_succ _ (e+1)]
    have : 0 < 2^(e+1) := Nat.pow_pos (by decide)
    omega
theorem fixed (f : Seq) (hf : f = indicator ∨ f = Z indicator) (e : ℕ) :
    Module.finrank F (Submodule.span F
      (Set.range (fun r : Fin (2^e) => dec (oddSeq f) e r.val))) = 2^e := by
  let k := fun r : Fin (2^e) => (⟨⟨e,by omega⟩,r⟩ : Idx e)
  have inj : Function.Injective k := by
    intro x y h
    exact Fin.ext (congrArg off h)
  exact (finrank_span_eq_card ((oddIndependent f hf e).comp k inj)).trans (Fintype.card_fin _)
end Ranks
