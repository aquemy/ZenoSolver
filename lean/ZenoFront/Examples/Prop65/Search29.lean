/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Examples.Prop65.Search

/-!
# Proposition 5.7: a piece of the search, decided by the kernel

`Prop65.search73_29`, `Prop65.search73_30`: the search of `Prop65/Search.lean` for part of the options of
the first plane, by `decide +kernel`.
-/

@[expose] public section

namespace ZenoFront

namespace Prop65

set_option maxRecDepth 100000 in
theorem search73_29 : ((opts73.drop 29).take 1).all (firstOK search73 opts73) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem search73_30 : ((opts73.drop 30).take 28).all (firstOK search73 opts73) = true := by
  decide +kernel

end Prop65

end ZenoFront
