import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155551_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155551_aux

theorem PEqualNP.Outside.L_meta_155551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427519885987492659 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155551_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155551_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
