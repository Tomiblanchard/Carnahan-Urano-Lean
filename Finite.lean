module
/- Small exact calculations in the manuscript. Lean 4.37, Std only. -/
public import Std

@[expose] public section

namespace IntegralMoonshine.FiniteChecks
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def D : List Nat := [1,3,4,5,9]
def row (s : Nat) := 11 :: D.map (fun x => (s+x)%11)
def idx := List.range 12
def rows := List.range 11
def rX := [0,5,6,9,4,1,2,8,7,3,10]
def rY := [4,5,8,3,0,1,7,6,2,9,10]
def X (i : Nat) := [0,1,8,4,3,9,10,7,2,5,6,11][i]!
def Y (i : Nat) := [0,7,3,2,8,9,6,1,4,5,10,11][i]!
def correctRows (f : Nat → Nat) (p : List Nat) : Bool :=
  rows.all fun s => idx.all fun i => (row s).contains i == (row p[s]!).contains (f i)

theorem design : (rows.all fun s => (rows.all fun t =>
    ((row s).filter (row t).contains).length == (if s==t then 6 else 3))) = true ∧
    (idx.map fun i => (rows.filter fun j => (row j).contains i).length % 3) =
      List.replicate 12 2 := by decide +kernel

def meetsOnce (s : List Nat) : Bool :=
  rows.any fun t => (s.filter (row t).contains).length == 1

theorem triples : (idx.all fun i => idx.all fun j => idx.all fun l =>
    if (i < j && j < l) then meetsOnce [i,j,l] else true) = true := by
  decide +kernel

def minor : Nat → List Nat → Int
  | 0, _ => 1
  | n+1, cs => ((List.range cs.length).map fun i =>
      if (row n).contains cs[i]! then
        (if (n + i) % 2 == 0 then 1 else -1) * minor n (cs.eraseIdx i)
      else 0).sum

theorem pivot : minor 6 (List.range 6) = -1 := by decide +kernel

theorem preserve : correctRows X rX = true ∧ correctRows Y rY = true ∧
    (idx.all fun i => X (X i) == i && Y (Y i) == i && X (Y i) == Y (X i)) = true ∧
    X 0 = 0 ∧ Y 0 = 0 ∧ X 2 ≠ 2 ∧ X 1 = 1 ∧ Y 1 ≠ 1 := by decide +kernel

def orbits := [[0],[11],[1,7],[5,9],[6,10],[2,3,4,8]]
def checkPart := (idx.all fun i =>
  ((orbits.filter fun o => o.contains i).length == 1)) &&
  (orbits.all fun o => o.all fun i =>
    (decide (i<12)) && idx.all fun j =>
      o.contains j == [i, X i, Y i, X (Y i)].contains j)

theorem orbit_check : checkPart = true ∧
    orbits.map (fun o => o.length) = [1,1,2,2,2,4] ∧
    orbits.map (fun o => 2*o.length) = [2,2,4,4,4,8] := by decide +kernel

/-- A linear automorphism preserving Q and the lattice axis acts with equal
    signs on the two axes. Entries are canonical residues modulo three. -/
def isPlane (a b c d : Nat) : Bool :=
  (a*d%3 != b*c%3) && (c==0) &&
   ((List.range 3).all fun s => (List.range 3).all fun t =>
      ((a*s+b*t)*(c*s+d*t))%3 == s*t%3)

theorem fusion : (List.range 3).all (fun a => (List.range 3).all fun b =>
    (List.range 3).all fun c => (List.range 3).all fun d =>
      !(isPlane a b c d) || (b==0 && c==0 && a==d && a != 0)) = true := by
  decide +kernel

theorem outer_class : ([-1,1] : List Int).all (fun t =>
    ([0,1,2] : List Int).all fun m =>
      (t+m)%3 != 0 || (t+2*m)%3 != 0) = true := by decide +kernel

/-- Squared norm of three times a component in either outer coset. -/
theorem a2_min (a b : Int) (h : a ≠ 0 ∨ b ≠ 0) :
    2 ≤ 2*a*a - 2*a*b + 2*b*b := by
  have pos (t : Int) (ht : t ≠ 0) : 0 < t*t := by
    have hsign : t < 0 ∨ 0 < t := by omega
    rcases hsign with hn|hp
    · exact Int.mul_pos_of_neg_of_neg hn hn
    · exact Int.mul_pos hp hp
  have sq (t : Int) : 0 ≤ t*t := by
    by_cases ht : t=0
    · subst t; decide
    have := pos t ht
    omega
  have sum : 2*a*a - 2*a*b + 2*b*b = a*a + b*b + (a-b)*(a-b) := by
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm b a]
    omega
  rw [sum]
  by_cases p : a=0
  · have hn := pos b (by omega)
    subst a
    simp only [Int.zero_mul,Int.zero_sub,Int.neg_mul,Int.mul_neg,Int.neg_neg]
    omega
  by_cases q : b=0
  · have hn := pos a p
    subst b
    simp only [Int.zero_mul,Int.sub_zero]
    omega
  have := sq (a-b)
  have := pos a p
  have := pos b q
  omega

#print axioms design
#print axioms triples
#print axioms pivot
#print axioms preserve
#print axioms orbit_check
#print axioms fusion
#print axioms outer_class
#print axioms a2_min


/- Eta arithmetic. The first entry is a power of two exponent l, giving
   the argument 2^l. The second is the signed exponent on eta. -/
abbrev Factors := List (Nat × Int)
def large : Factors := [(1,-2),(2,1),(3,3),(4,-1),(5,-1)]
def square : Factors := large.map (fun p => (p.1-1,2*p.2))
def denom : Factors := [(1,2),(2,3),(3,1)]
def reciprocal (m : Nat) (L : Factors) := L.map (fun p => (m-p.1,p.2))
def ord24 (L : Factors) := (L.map (fun p => 2^p.1 * p.2)).sum
def balance (L : Factors) := (L.map (fun p => (p.1:Int)*p.2)).sum
def checks (m : Nat) (L : Factors) :=
  ((L.map Prod.snd).sum,ord24 L,ord24 (reciprocal m L),balance L)

theorem eta :
    checks 8 large = (0,-24,-120,0) ∧
    checks 6 square = (0,-24,-120,0) ∧
    checks 6 denom = (6,24,120,11) ∧
    (reciprocal 8 large).filter (fun p => p.1 ≤ 3) = [(3,-1)] ∧
    (reciprocal 6 denom).filter (fun p => p.1 ≤ 3) = [(3,1)] := by
  decide +kernel

def cList := [1,2,4,8,16,32,64]
def lhs (L : Factors) (c : Nat) : Int :=
  (L.map fun p => (Int.ofNat (64 / 2^p.1 * (Nat.gcd c (2^p.1))^2)) * p.2).sum
def rhs (c : Nat) (v : Int) : Int := 24*(Nat.gcd (c*c) 64 : Int)*v
def ordersH : List Int := [-5,3,3,0,-1,-1,-1]
def ordersE : List Int := [5,5,3,1,1,1,1]
def copies := cList.map fun c =>
    let d := Nat.gcd c (64/c)
    ((List.range d).filter (fun i => Nat.gcd i d == 1)).length

theorem cusps :
    cList.map (lhs square) = List.zipWith rhs cList ordersH ∧
    cList.map (lhs denom) = List.zipWith rhs cList ordersE ∧
    copies = [1,1,2,4,2,1,1] ∧
    (List.zipWith (fun c v => if v%2==0 then 0 else c) copies ordersH).sum = 8 ∧
    (List.zipWith (fun c v => c * (-v).toNat) copies ordersH).sum = 9 := by
  decide +kernel

theorem genera (index cusps branches g h : Int)
    (h₁ : index=96) (h₂ : cusps=12) (h₃ : branches=8)
    (h₄ : 12*(g-1)=index-6*cusps) (h₅ : 2*h-2=2*(2*g-2)+branches) :
    g = 3 ∧ h = 9 := by omega

theorem unramified (e : Nat) (h : e ∣ 5) (k : e ∣ 3) : e = 1 := by
  have m : e ∣ 1 := Nat.dvd_gcd h k
  exact Nat.eq_one_of_dvd_one m

/-- The parity implication in Definition 5.8. -/
theorem parity (a b : Int) (same : a % 2 = b % 2) : (a-1)*b % 2 = 0 := by
  rw [Int.mul_emod]
  have u : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases u with h|h
  · have : b % 2 = 0 := by omega
    rw [this,Int.mul_zero]; decide
  · have : (a-1) % 2 = 0 := by omega
    rw [this,Int.zero_mul]; decide

#print axioms eta
#print axioms cusps
#print axioms genera
#print axioms unramified
#print axioms parity

/- Three pairs in the isometry of the two rank-six lattices.
   Test the image formula modulo three on all residues of p. -/
def witness (p q r : Nat) :=
  [p+q+2*r,p+2*r,2*p+q+2*r,p+2*q+r,2*p, q+r]

def rankSix (p q r : Nat) :=
  let k := p+q+2*r
  [p+k,q+k,2*p,2*q,r+k,2*r]

def expandAt (u : List Nat) (i : Nat) :=
  ((List.range 6).map fun j => if orbits[j]!.contains i then u[j]! else 0).sum

def buildAt (a : List Nat) (i : Nat) :=
  ((List.range 6).map fun j => if (row j).contains i then a[j]! else 0).sum

theorem isometry_mod_three :
    ((List.range 3).all fun p => (List.range 3).all fun q => (List.range 3).all fun r =>
      idx.all fun i => expandAt (rankSix p q r) i % 3 == buildAt (witness p q r) i % 3) =
    true := by decide +kernel

theorem isometry_norm (v w : Int) :
    (v+2*w)*(v+2*w) + 2*(-v+w)*(-v+w) = 3*(v*v+2*w*w) := by
  simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
    Int.mul_assoc, Int.mul_comm w v, Int.mul_left_comm v 2, Int.mul_left_comm w 2]
  omega

def thetaOrders : List Int := [0,4,2,1,0,0,0]
def poleMult := List.zipWith (fun a b => (a-b).toNat) ordersE thetaOrders

theorem degreeTwelve :
    poleMult = [5,1,1,0,1,1,1] ∧
    (List.zipWith (fun a b => a*b) poleMult copies).sum = 12 := by decide +kernel

#print axioms isometry_mod_three
#print axioms isometry_norm
#print axioms degreeTwelve

end IntegralMoonshine.FiniteChecks

