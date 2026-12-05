import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153582_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_153582_aux

theorem PEqualNP.Outside.L_meta_153582 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13902824186720550960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_153582_aux.witness,
   by simp [PEqualNP.Outside.L_meta_153582_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
