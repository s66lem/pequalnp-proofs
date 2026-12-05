import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155525_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [5, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155525_aux

theorem PEqualNP.Outside.L_meta_155525 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069427101887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 :=
  ⟨PEqualNP.Outside.L_meta_155525_aux.witness,
   by simp [PEqualNP.Outside.L_meta_155525_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
