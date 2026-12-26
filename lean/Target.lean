import SkewLong

namespace Signed
def target (p P c m h : Nat) :=
  min (p*P) ((h*c+1)*P) - if h = 2 ∧ 2*c+1 = p ∧ 2*m < p*P then 1 else 0

end Signed
