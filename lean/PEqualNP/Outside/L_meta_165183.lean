import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165183_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [0, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_165183_aux

theorem PEqualNP.Outside.L_meta_165183 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743730106597290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_165183_aux.witness,
   by simp [PEqualNP.Outside.L_meta_165183_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
