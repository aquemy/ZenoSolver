/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Examples.Prop65.Search

/-!
# Proposition 5.7: a piece of the search, decided by the kernel

`Prop65.search73_0`, `Prop65.search73_4`, `Prop65.search73_5`: the search of `Prop65/Search.lean` for part of the options of
the first plane, by `decide +kernel`.
-/

@[expose] public section

namespace ZenoFront

namespace Prop65

set_option maxRecDepth 100000 in
theorem search73_0 : ((opts73.drop 0).take 4).all (firstOK search73 opts73) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem search73_4 : ((opts73.drop 4).take 1).all (firstOK search73 opts73) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem search73_5 : ((opts73.drop 5).take 24).all (firstOK search73 opts73) = true := by
  decide +kernel

end Prop65

end ZenoFront
