import TheoremOne
namespace Signed

-- Singleton, first order, binary saturation, strict power endpoint,
-- both sides of the exceptional cutoff, and two higher-order examples.
example : answer 5 3 1 7 = 1 := by decide
example : answer 5 3 64 1 = 64 := by decide
example : answer 2 5 9 2 = 16 := by decide
example : top 5 25 3 = 5 ∧ top 5 26 3 = 25 := by decide
example : answer 3 2 4 2 = 8 ∧ answer 3 2 5 2 = 9 := by decide
example : answer 5 2 6 3 = 20 ∧ answer 5 3 35 3 = 100 := by decide

end Signed
