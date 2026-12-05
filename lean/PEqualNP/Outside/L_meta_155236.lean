import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155236_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155236_aux

theorem PEqualNP.Outside.L_meta_155236 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14719113782525689856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155236_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155236_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
