import Guarded
def main : IO Unit := do
  for n in [0,1,2,3,4,9,15,25,31,32,33,49,63,64,65,81,97,100,121,127,128,129,169,255,256,257] do
    let expected := (List.range (n+1)).filter (fun x => decide (Nat.Prime x))
    let got := Certified.primes n
    unless got == expected do throw (IO.userError s!"mismatch {n}")
    IO.println s!"N={n} primes={got.length} OK"
