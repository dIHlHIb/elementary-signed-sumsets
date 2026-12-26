import Std

namespace Signed

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Vectors of residues. The operations on Fin p are modulo p. -/
abbrev V (p r : Nat) := Fin r → Fin p

instance {p r : Nat} [NeZero p] : Zero (V p r) := ⟨fun _ => 0⟩
instance {p r : Nat} : Add (V p r) := ⟨fun x y i => x i + y i⟩
instance {p r : Nat} [NeZero p] : Neg (V p r) := ⟨fun x i => (0 : Fin p) - x i⟩

abbrev Sub (G : Type) := G → Prop

variable {G : Type}

def Enum (A : Sub G) (l : List G) := l.Nodup ∧ ∀ x, x ∈ l ↔ A x

/-- Exact cardinality, independent of the order of enumeration. -/
def Size (A : Sub G) (n : Nat) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.length = n ∧ ∀ x, x ∈ l ↔ A x

noncomputable def card (A : Sub G) : Nat :=
  open Classical in if h : ∃ n, Size A n then h.choose else 0

section
variable [Zero G] [Add G] [Neg G]

def times (x : G) : Nat → G
  | 0 => 0
  | n+1 => times x n + x

/-- The sign chosen at an index with the indicated integer coefficient. -/
def signAt (x : G) : Int → G
  | .ofNat _ => x
  | .negSucc _ => -x

/-- Integral scalar multiplication by repeated addition. -/
def zsmul (z : Int) (x : G) : G := times (signAt x z) z.natAbs

def norm (w : List (G × Int)) := (w.map (fun a => a.2.natAbs)).sum

def linear : List (G × Int) → G
  | [] => 0
  | (x,z)::w => zsmul z x + linear w

/-- Enumerate each element of A once and attach an integer coefficient.
The sum of the absolute values is exactly h. -/
def integerSums (h : Nat) (A : Sub G) : Sub G :=
  fun y => ∃ w : List (G × Int), Enum A (w.map Prod.fst) ∧ norm w = h ∧ linear w = y

end

def plus [Add G] (A B : Sub G) : Sub G :=
  fun z => ∃ x y, A x ∧ B y ∧ x + y = z

def sums [Zero G] [Add G] (A : Sub G) : Nat → Sub G
  | 0 => fun z => z = 0
  | k+1 => plus (sums A k) A

/-- Choose one sign per index before taking h summands with repetition.
The multiplicity at index a, with its chosen sign, is its integer coefficient.
Unused indices can receive either sign. -/
def signed [Zero G] [Add G] [Neg G] (h : Nat) (A : Sub G) : Sub G :=
  fun z => ∃ f : G → G, (∀ x, A x → f x = x ∨ f x = -x) ∧
    sums (fun y => ∃ x, A x ∧ f x = y) h z

/-- A lower bound for every set of size m together with an attaining set. -/
def MinAt (F : Sub G → Sub G) (m n : Nat) : Prop :=
  (∀ A, card A = m → n ≤ card (F A)) ∧
  ∃ A, card A = m ∧ card (F A) = n

/-- Search down from exponent r-1 for the largest power strictly below m. -/
def top (p m : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => if p^i < m then p^i else top p m i

def answer (p r m h : Nat) : Nat :=
  if m = 1 then 1 else if h = 1 then m else
  let P := top p m r
  let c := (m-1)/P
  let e := if h = 2 ∧ 2*c+1 = p ∧ 2*m < p*P then 1 else 0
  P * min p (h*c+1) - e

/-- Equivalent formulation using a fixed sign at each index. See theorem_one
for the statement in terms of integerSums. -/
def MainClaim : Prop :=
  ∀ (p r m h : Nat) [NeZero p], Prime p → 1 ≤ r → 1 ≤ m → m ≤ p^r → 1 ≤ h →
    MinAt (signed (G := V p r) h) m (answer p r m h)

end Signed
