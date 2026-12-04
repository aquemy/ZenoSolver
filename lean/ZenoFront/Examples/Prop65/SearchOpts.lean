/-
Copyright (c) 2026 Hother. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZenoFront.Examples.Prop65.Search

/-!
# Proposition 5.7: the options of the search, decided by the kernel

`Prop65.opts73_eq`: the plane options of the search of `Prop65/Search.lean` are the literal list
`Prop65.opts73`, by `decide +kernel`.
-/

@[expose] public section

namespace ZenoFront

namespace Prop65

set_option maxRecDepth 100000 in
theorem opts73_eq : search73.opts = opts73 := by decide +kernel

end Prop65

end ZenoFront
