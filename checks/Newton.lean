import Std
/- Lean 4.19.0. No external dependencies. These lemmas isolate algebraic
   and order arguments. Imported analytic and algorithmic bounds are external. -/
namespace Newton

-- Boolean values indexed by n bits. Split on the last bit.
def Cube : Nat → Type
  | 0 => Bool
  | n+1 => Cube n × Cube n

def plus : (n : Nat) → Cube n → Cube n → Cube n
  | 0,x,y => xor x y
  | n+1,x,y => (plus n x.1 y.1, plus n x.2 y.2)

def zeta : (n : Nat) → Cube n → Cube n
  | 0,x => x
  | n+1,x => (zeta n x.1, plus n (zeta n x.1) (zeta n x.2))

theorem cancel (n : Nat) (x y : Cube n) : plus n x (plus n x y) = y := by
  induction n with
  | zero => change Bool at x y; cases x <;> cases y <;> rfl
  | succ n ih => simp only [plus, ih]; rfl

theorem exchange (n : Nat) (a b c d : Cube n) :
    plus n (plus n a b) (plus n c d) = plus n (plus n a c) (plus n b d) := by
  induction n with
  | zero =>
    change Bool at a b c d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  | succ n ih =>
    simp only [plus]
    apply Prod.ext <;> exact ih .. 

theorem linear (n : Nat) (x y : Cube n) :
    zeta n (plus n x y) = plus n (zeta n x) (zeta n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [plus, zeta, ih]
    exact congrArg (Prod.mk _) (exchange n ..)

theorem involution (n : Nat) (x : Cube n) : zeta n (zeta n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zeta, linear, ih, cancel]; rfl

-- Exact-weight pair, oriented at a distinguishing bit.
theorem adaptive (a b x y : Bool) (diff : xor a b = true) :
    let q := xor (a && x) (b && y)
    (q, xor q (xor x y)) = if a then (x,y) else (y,x) := by
  cases a <;> cases b <;> cases x <;> cases y <;> first | contradiction | decide

-- A linear sketch whose kernel is trivial on all symmetric differences is exact.
theorem recover {V S : Type} (enc : V → S) (add : V → V → V)
    (sub : S → S → S) (zero : S) (light : V → Prop)
    (lin : ∀ a b, enc (add a b) = sub (enc a) (enc b))
    (self : ∀ s, sub s s = zero)
    (dist : ∀ a b, light a → light b → enc (add a b) = zero → a=b)
    (a b : V) (ha : light a) (hb : light b) (eq : enc a = enc b) : a=b := by
  apply dist a b ha hb
  rw [lin, eq, self]

-- No alphabet or support size restriction. Strict loss on any wrong output.
theorem certificate {V : Type} (wt : V → Nat) (decode : V → V)
    (loss : ∀ v, decode v ≠ v → wt (decode v) < wt v)
    (xs : List V) (eq : ((xs.map decode).map wt).sum = (xs.map wt).sum) :
    xs.map decode = xs := by
  have bound : ∀ ys : List V, ((ys.map decode).map wt).sum ≤ (ys.map wt).sum := by
    intro ys
    induction ys with
    | nil => exact Nat.le_refl _
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      by_cases h : decode a = a
      · rw [h]; omega
      · have := loss a h; omega
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at eq
    have := bound t
    by_cases h : decode a = a
    · rw [h] at eq
      rw [List.map_cons,h,ih (by omega)]
    · have := loss a h; omega

theorem carry (B i j r s c t : Nat) (h : r+s=B*c+t) :
    (B*i+r)+(B*j+s)=B*(i+j+c)+t := by
  simp only [Nat.mul_add]
  omega

theorem noFeedback (p W : Nat) (h : W ≤ 8*p) : p+W ≤ 9*p := by omega

-- One additional floor can lose at most one unit (fixed rational grid).
theorem floorStep (a b t u v : Nat) (ha : a=t*u + a%t)
    (hb : b=t*v + b%t) (ht : 0<t) :
    t*(u+v) ≤ a+b ∧ a+b < t*(u+v+2) := by
  have := Nat.mod_lt a ht
  have := Nat.mod_lt b ht
  simp only [Nat.mul_add,Nat.mul_two]; omega

theorem window (f : Nat → Nat) (mono : ∀ i j, i ≤ j → f i ≤ f j)
    (m x e j J : Nat) (loss : e ≤ f m ∧ f m ≤ e+j) (bound : j ≤ J) :
    (m ≤ x → e ≤ f x) ∧ (e ≤ f x → x < m → f m ≤ f x + J) := by
  constructor
  · intro h; exact Nat.le_trans loss.1 (mono m x h)
  · omega

theorem prune (fm j e threshold : Nat) (loss : fm ≤ e+j)
    (skip : threshold+j < fm) : threshold < e := by omega

theorem radixSize (P q p X B : Nat) (hp : 0<p) (id : B*p=P*q)
    (lo : P*q ≤ X*p) (hi : X*p ≤ 3*(P*q)) : B ≤ X ∧ X ≤ 3*B := by
  rw [← id] at lo hi
  rw [← Nat.mul_assoc] at hi
  exact ⟨Nat.le_of_mul_le_mul_right lo hp, Nat.le_of_mul_le_mul_right hi hp⟩

-- Pivot coordinates of a general binary linear code. free is probed separately.
theorem systematic {P F S : Type} (pivot : P → S) (extra : F → S)
    (inv : S → P) (add : S → S → S)
    (left : ∀ p, inv (pivot p) = p)
    (undo : ∀ a b, add (add a b) b = a)
    (p : P) (f : F) :
    (inv (add (add (pivot p) (extra f)) (extra f)), f) = (p,f) := by
  rw [undo,left]

-- Binary arithmetic of a one-coordinate elimination projection.
theorem erase (x y b : Bool) :
    xor (xor y (x && b)) (x && b) = y := by
  cases x <;> cases y <;> cases b <;> rfl

-- If all additional submasks have a proper divisor, the prime support is unchanged.
def Prime (n : Nat) := 2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
theorem obstruct (d n : Nat) (hd : 1 < d) (hlt : d < n) (dvd : d ∣ n) :
    ¬ Prime n := by
  intro h
  have := h.2 d dvd
  omega
theorem preserve (low high : Nat → Prop)
    (keep : ∀ i, low i → high i)
    (bad : ∀ i, high i → ¬low i → ∃ d, 1 < d ∧ d < i ∧ d ∣ i) (i : Nat) :
    (high i ∧ Prime i) ↔ (low i ∧ Prime i) := by
  constructor
  · intro h
    by_cases hl : low i
    · exact ⟨hl,h.2⟩
    · obtain ⟨d,a,b,c⟩ := bad i h.1 hl
      exact False.elim (obstruct d i a b c h.2)
  · intro h; exact ⟨keep i h.1,h.2⟩

-- Sum of floor losses for any number of factors, using a local floor law.
def product : List Nat → Nat
  | [] => 1
  | a::t => a * product t
theorem losses (f : Nat → Nat)
    (step : ∀ x y, f x + f y ≤ f (x*y) ∧ f (x*y) ≤ f x + f y + 1)
    (ds : List Nat) (k : Nat) :
    f k + (ds.map f).sum ≤ f (k*product ds) ∧
    f (k*product ds) ≤ f k + (ds.map f).sum + ds.length := by
  induction ds generalizing k with
  | nil => simp [product]
  | cons a t ih =>
    have := step k a
    have old := ih (k*a)
    simp only [List.map_cons,List.sum_cons,product,List.length_cons,←Nat.mul_assoc]
    omega

-- Karatsuba recombination for any commutative characteristic-two coefficient type.
theorem middle {K : Type} (a b c d : K) (add mul : K → K → K)
    (dist : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z))
    (dist' : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z))
    (ex : ∀ x y z w, add (add x y) (add z w) = add (add x w) (add y z))
    (undo : ∀ x y, add x (add x y) = y) :
    add (add (mul a c) (mul b d)) (mul (add a b) (add c d)) =
      add (mul a d) (mul b c) := by
  rw [dist',dist,dist,ex (mul a c) (mul a d) (mul b c) (mul b d),undo]

-- Cost proxy. The analytic input gives y ≤ z, e.g. log z ≤ z.
theorem proxy (y z L R : Nat) (budget : L ≤ R*y) (bound : y ≤ z) :
    L ≤ R*z := Nat.le_trans budget (Nat.mul_le_mul_left R bound)
-- Erasure and exactly one distinguished measurement.
theorem indispensable {X I : Type} (row : X → I → Bool) (x y : X) (k : I)
    (diff : row x k ≠ row y k) (same : ∀ i, i ≠ k → row x i = row y i)
    (use : I → Prop)
    (sep : (∀ i, use i → row x i = row y i) → x=y) : use k := by
  apply Classical.byContradiction; intro h
  have eq := sep (fun i hi => same i (by intro hk; rw [hk] at hi; exact h hi))
  exact diff (congrArg (fun u => row u k) eq)

-- With a nonempty list of extra summands of shape 2 + m*q,
-- t plus their sum has the proper divisor t + 2*length.
theorem highDivisor (qs : List Nat) (m t : Nat) (id : m=t+2*qs.length)
    (big : 0<qs.sum) (valid : 1<m) :
    ¬Prime (t+(qs.map (fun q => 2+m*q)).sum) := by
  have split : ∀ l : List Nat, (l.map (fun q => 2+m*q)).sum = 2*l.length + m*l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.mul_add]
      omega
  rw [split,←Nat.add_assoc,←id]
  apply obstruct m _ valid
  · have := Nat.mul_pos (by omega : 0 < m) big; omega
  · exact ⟨1+qs.sum,by rw [Nat.mul_add,Nat.mul_one]⟩

-- Arbitrary-length XOR sum of zero-padded singleton columns is linear.
def parity (xs : List Bool) := xs.foldr xor false
theorem superpose (xs : List (Bool × Bool)) :
    parity (xs.map (fun p => xor p.1 p.2)) =
    xor (parity (xs.map Prod.fst)) (parity (xs.map Prod.snd)) := by
  induction xs with
  | nil => rfl
  | cons p t ih =>
    have step : ∀ x y a b : Bool, xor (xor x y) (xor a b) = xor (xor x a) (xor y b) := by
      intro x y a b; cases x <;> cases y <;> cases a <;> cases b <;> rfl
    simp only [List.map_cons, parity, List.foldr_cons] at *
    rw [ih,step]

-- Finite worked example at 1005, with a binary XOR syndrome.
def rowMasks : List Nat := [0,1,2,3,4,5,6,8,9,10,12]
def singleton (j : Nat) : Nat := rowMasks.foldr
    (fun t w => (if j &&& t == 0 then 1 else 0) + 2*w) 0
def word (l : List Nat) : Nat := (l.map singleton).foldl Nat.xor 0
theorem worked : word [4,12,8,12,6,4,14,12,12,6,12,4] = 1020 ∧
    singleton 12 = 15 ∧ (1020 ^^^ singleton 12) = word [4,8,14] ∧
    word [4,8,14] = 1011 := by decide
#print axioms cancel
#print axioms exchange
#print axioms linear
#print axioms involution
#print axioms adaptive
#print axioms recover
#print axioms certificate
#print axioms carry
#print axioms noFeedback
#print axioms floorStep
#print axioms window
#print axioms prune
#print axioms radixSize
#print axioms systematic
#print axioms erase
#print axioms obstruct
#print axioms preserve
#print axioms losses
#print axioms middle
#print axioms proxy
#print axioms indispensable
#print axioms highDivisor
#print axioms superpose
#print axioms worked
end Newton

namespace Newton
inductive Tree (I X : Type) where
  | leaf (result : X)
  | ask (i : I) (next : Bool → Tree I X)

variable {I X : Type}
def run (r : I → Bool) : Tree I X → X
  | .leaf x => x
  | .ask i next => run r (next (r i))
def path (r : I → Bool) : Tree I X → List I
  | .leaf _ => []
  | .ask i next => i :: path r (next (r i))

theorem samePath (a b : I → Bool) (t : Tree I X)
    (eq : ∀ i, i ∈ path a t → a i = b i) : run a t = run b t := by
  induction t with
  | leaf x => rfl
  | ask i next ih =>
    have e := eq i (by simp [path])
    simp only [run]
    rw [←e]
    apply ih
    intro j h
    exact eq j (by simp [path,h])

theorem forcedPath (a b : I → Bool) (k : I) (t : Tree I X)
    (same : ∀ j, j ≠ k → a j = b j) (diff : run a t ≠ run b t) :
    k ∈ path a t := by
  apply Classical.byContradiction
  intro absent
  apply diff
  apply samePath
  intro j hj
  apply same
  intro eq
  rw [eq] at hj
  contradiction
#print axioms samePath
#print axioms forcedPath
end Newton
