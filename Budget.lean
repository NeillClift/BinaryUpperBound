module

public import Normalize

@[expose] public section

namespace BUB

/-- Ratios between successive normalized prefixes, largest prefix first. -/
def budget : ℕ → List ℚ
  | 0 => []
  | j+1 => if j = 0 then [] else (mant (j+1) / mant j) :: budget j

end BUB
