module
import all Init.Data.Array.Basic
public import Paper.External
@[expose] public section
/-! Numerical comparison to the signed DT code and flip bits of the
census. The identification of a census name with a knot is external. -/
namespace Paper
open Knot846

/-- The four edge labels after turning over the projection. -/
def turnover (m : ℕ) (p : ℕ × ℕ × ℕ × ℕ) :=
  let (a,b,c,d) := p
  if d = b%m+1 then (b,a,d,c) else (d,c,b,a)

def dtEntry (m : ℕ) (p : ℕ × ℕ × ℕ × ℕ) : ℕ × ℤ × Bool :=
  let (u,v,_,z) := turnover m p
  let o := if z = v%m+1 then v else z
  let bit := decide (u < o) == decide (o = z)
  if u%2 = 1 then (u,-(o:ℤ),bit) else (o,(u:ℤ),bit)

def dtRows (d : PD) : List (List (ℤ × Bool)) :=
  let entries := d.toList.map (dtEntry (2*d.size))
  (List.range d.size).map fun i =>
    (entries.filter (fun f => f.1 == 2*i+1)).map Prod.snd

/-- 'lalcFGhKJIlABED.010111011000' in signed numeric form. -/
def census : List (ℤ × Bool) :=
  [(6,false),(-12,true),(-14,false),(16,true),(-22,true),(-20,true),
   (-18,false),(24,true),(-2,true),(-4,false),(-10,false),(-8,false)]

theorem dt_check : dtRows pd = census.map (fun x => [x]) ∧
    (∀ i : Fin 12, ((dtRows pd).flatten.map fun x => x.1.natAbs).count (2*i.val+2) = 1) := by
  decide +kernel
end Paper
